/-
The fusion rules of SU(2) at level `ℓ - 2` for the images of the Weyl modules in the quotient of
the tilting modules of quantum `sl₂` by the negligible morphisms.
-/
import Canon.Lemmas.QuantumSl2.TiltingSimples
import Canon.Lemmas.QuantumSl2.TiltingSum
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.Semisimple.PieriRecursion

/-!
# The fusion rules of the images of the Weyl modules

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ = K + 2`, and let `W_0, …, W_K` be
the images of the Weyl modules with their divided powers in the quotient of the tilting modules
of quantum `sl₂` by the negligible morphisms (`QuantumSl2.VerlindeCat.weylSeq`).

* `QuantumSl2.VerlindeCat.homOrthogonal_weylSeq`,
  `QuantumSl2.VerlindeCat.nonempty_decomposition_weylSeq`: the objects `W_0, …, W_K` are a
  Hom-orthogonal family, and every object is a finite direct sum of members of this family.
* `QuantumSl2.VerlindeCat.hasFiniteBiproducts`: the quotient has finite biproducts.
* `QuantumSl2.VerlindeCat.finrank_hom_weylSeq_fundamental_tensor`: the rule for the fundamental
  object, `dim Hom (W_c, V ⊗ W_d) = 1` when `c` and `d` differ by one and `0` otherwise.
* `QuantumSl2.VerlindeCat.finrank_hom_weylSeq_tensor`: the fusion rules of SU(2) at level `K`,
  `dim Hom (W_c, W_a ⊗ W_b) = 1` when `|a - b| ≤ c ≤ min (a + b, 2 K - a - b)` and
  `c ≡ a + b` modulo `2`, and `0` otherwise.
* `QuantumSl2.VerlindeCat.exists_bicone_weylSeq_tensor`: the object `W_a ⊗ W_b` is the direct sum
  of the `W_c` with `c` in this range, each taken once.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory Limits CategoryTheory.Semisimple

universe u

variable {k : Type u} [Field k]

namespace VerlindeCat

/-- The quotient of the tilting modules by the negligible morphisms has a zero object: the image
of a zero object of the category of tilting modules. -/
instance hasZeroObject (s : kˣ) : HasZeroObject (VerlindeCat s) := by
  have : HasZeroObject (TiltingCat (s ^ 2)) := hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := TiltingCat (s ^ 2))
  exact ⟨⟨(tiltingNegligibleIdeal s).quotientFunctor.obj Z,
    (tiltingNegligibleIdeal s).quotientFunctor.map_isZero hZ⟩⟩

/-- The quotient of the tilting modules by the negligible morphisms has finite biproducts. -/
instance hasFiniteBiproducts (s : kˣ) : HasFiniteBiproducts (VerlindeCat s) :=
  have : HasFiniteProducts (VerlindeCat s) := hasFiniteProducts_of_has_binary_and_terminal
  HasFiniteBiproducts.of_hasFiniteProducts

variable {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

/-- The objects `W_0, …, W_K`, `K + 2 = ℓ`, are a Hom-orthogonal family: there are no non-zero
morphisms between two different members. -/
theorem homOrthogonal_weylSeq (K : ℕ) (hK : K + 2 = ℓ) :
    HomOrthogonal fun i : Fin (K + 1) => weylSeq hℓ hs i := fun i j hij =>
  ⟨fun f g => (hom_weylSeq_eq_zero hℓ hs (fun h => hij (Fin.ext h)) (by omega) (by omega) f).trans
    (hom_weylSeq_eq_zero hℓ hs (fun h => hij (Fin.ext h)) (by omega) (by omega) g).symm⟩

/-- The identity of a member `W_i`, `i ≤ K`, `K + 2 = ℓ`, of the sequence `weylSeq` is not
zero. -/
theorem id_weylSeq_ne_zero (K : ℕ) (hK : K + 2 = ℓ) (i : Fin (K + 1)) :
    𝟙 (weylSeq hℓ hs i) ≠ 0 :=
  have := simple_weylSeq hℓ hs i (by omega)
  id_nonzero _

/-- Every object is a finite direct sum of members of the family `W_0, …, W_K`, `K + 2 = ℓ`. -/
theorem nonempty_decomposition_weylSeq (K : ℕ) (hK : K + 2 = ℓ) (Z : VerlindeCat s) :
    Nonempty (Decomposition (fun i : Fin (K + 1) => weylSeq hℓ hs i) Z) := by
  obtain ⟨J, _, n, u, v, hn, huv⟩ := exists_sum_comp_eq_id hℓ hs Z
  exact Decomposition.nonempty_of_sum_comp_eq_id (k := k) (homOrthogonal_weylSeq hℓ hs K hK)
    (fun i f => end_weylSeq hℓ hs i f) (fun j => (⟨n j, by have := hn j; omega⟩ : Fin (K + 1)))
    u v huv

/-- The spaces of morphisms from a member of the family `W_0, …, W_K`, `K + 2 = ℓ`, to any object
are finite-dimensional. -/
theorem finite_hom_weylSeq (K : ℕ) (hK : K + 2 = ℓ) (c : ℕ) (hc : c ≤ K) (Z : VerlindeCat s) :
    Module.Finite k (weylSeq hℓ hs c ⟶ Z) :=
  (nonempty_decomposition_weylSeq hℓ hs K hK Z).some.finite_hom
    (homOrthogonal_weylSeq hℓ hs K hK) (fun i f => end_weylSeq hℓ hs i f)
    (id_weylSeq_ne_zero hℓ hs K hK) ⟨c, by omega⟩

/-- The space of morphisms between two members `W_c`, `W_d` of the family `W_0, …, W_K`,
`K + 2 = ℓ`, has dimension `1` for `c = d` and `0` otherwise. -/
theorem finrank_hom_weylSeq (K : ℕ) (hK : K + 2 = ℓ) (c d : ℕ) (hc : c ≤ K) (hd : d ≤ K) :
    Module.finrank k (weylSeq hℓ hs c ⟶ weylSeq hℓ hs d) = if c = d then 1 else 0 :=
  (finrank_hom_family (k := k) (homOrthogonal_weylSeq hℓ hs K hK)
    (fun i f => end_weylSeq hℓ hs i f) (id_weylSeq_ne_zero hℓ hs K hK)
    ⟨c, by omega⟩ ⟨d, by omega⟩).trans (if_congr Fin.mk_eq_mk rfl rfl)

/-- The rule for the fundamental object `V`: for `c, d ≤ K`, `K + 2 = ℓ`, the space of morphisms
from `W_c` to `V ⊗ W_d` has dimension `1` when `c` and `d` differ by one and `0` otherwise. -/
theorem finrank_hom_weylSeq_fundamental_tensor (K : ℕ) (hK : K + 2 = ℓ) (c d : ℕ) (hc : c ≤ K)
    (hd : d ≤ K) :
    Module.finrank k (weylSeq hℓ hs c ⟶ fundamental s ⊗ weylSeq hℓ hs d) =
      if c = d + 1 ∨ c + 1 = d then 1 else 0 := by
  have hiso : ∀ {A B : VerlindeCat s} (V : VerlindeCat s), Nonempty (A ≅ B) →
      Module.finrank k (V ⟶ A) = Module.finrank k (V ⟶ B) := by
    rintro A B V ⟨e⟩
    exact (Linear.homCongr k (Iso.refl V) e).finrank_eq
  rcases d with _ | t
  · obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
    obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one hℓ hs
    rw [hiso _ ⟨whiskerLeftIso (fundamental s) e0 ≪≫ ρ_ (fundamental s) ≪≫ e1⟩]
    by_cases h1 : 1 ≤ K
    · rw [finrank_hom_weylSeq hℓ hs K hK c 1 hc h1]
      exact if_congr (by omega) rfl rfl
    · have hz : IsZero (weylSeq hℓ hs 1) :=
        (isZero_weylSeq_iff hℓ hs (show 1 < ℓ by omega)).2 (by omega)
      have : Subsingleton (weylSeq hℓ hs c ⟶ weylSeq hℓ hs 1) := ⟨fun f g => hz.eq_of_tgt f g⟩
      rw [Module.finrank_zero_of_subsingleton, if_neg (by omega)]
  · obtain ⟨e⟩ := nonempty_fundamental_tensor_weylSeq_iso hℓ hs (show t + 2 < ℓ by omega)
    have := finite_hom_weylSeq hℓ hs K hK c hc (weylSeq hℓ hs (t + 2))
    have := finite_hom_weylSeq hℓ hs K hK c hc (weylSeq hℓ hs t)
    rw [hiso _ ⟨e⟩, finrank_hom_of_binary (K := k) biprod.inl biprod.fst biprod.inr biprod.snd
      biprod.inl_fst biprod.inr_snd biprod.inl_snd biprod.inr_fst biprod.total (weylSeq hℓ hs c),
      finrank_hom_weylSeq hℓ hs K hK c t hc (by omega)]
    by_cases ht : t + 2 ≤ K
    · rw [finrank_hom_weylSeq hℓ hs K hK c (t + 2) hc ht]
      split_ifs <;> omega
    · have hz : IsZero (weylSeq hℓ hs (t + 2)) :=
        (isZero_weylSeq_iff hℓ hs (show t + 2 < ℓ by omega)).2 (by omega)
      have : Subsingleton (weylSeq hℓ hs c ⟶ weylSeq hℓ hs (t + 2)) :=
        ⟨fun f g => hz.eq_of_tgt f g⟩
      rw [Module.finrank_zero_of_subsingleton]
      split_ifs <;> omega

/-- **The fusion rules of SU(2) at level `K`** for the images `W_0, …, W_K`, `K + 2 = ℓ`, of the
Weyl modules: for `a, b, c ≤ K` the space of morphisms from `W_c` to `W_a ⊗ W_b` has dimension
`1` when `a ≤ b + c`, `b ≤ a + c`, `c ≤ a + b`, `a + b + c ≤ 2 K` and `a + b + c` is even, and
dimension `0` otherwise. -/
theorem finrank_hom_weylSeq_tensor (K : ℕ) (hK : K + 2 = ℓ) (a b c : ℕ) (ha : a ≤ K)
    (hb : b ≤ K) (hc : c ≤ K) :
    Module.finrank k (weylSeq hℓ hs c ⟶ weylSeq hℓ hs a ⊗ weylSeq hℓ hs b) =
      if a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * K ∧ (a + b + c) % 2 = 0
        then 1 else 0 := by
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
  obtain ⟨e1⟩ := nonempty_fundamental_iso_weylSeq_one hℓ hs
  have h := finrank_hom_of_pieri (K := k) K (fun i => weylSeq hℓ hs i)
    (homOrthogonal_weylSeq hℓ hs K hK) (fun i f => end_weylSeq hℓ hs i f)
    (id_weylSeq_ne_zero hℓ hs K hK) (nonempty_decomposition_weylSeq hℓ hs K hK)
    (tensorLeft (fundamental s)) (tensorRight (weylSeq hℓ hs b)) b hb
    ⟨whiskerRightIso e0 (weylSeq hℓ hs b) ≪≫ λ_ (weylSeq hℓ hs b)⟩
    ⟨whiskerRightIso e1.symm (weylSeq hℓ hs b)⟩
    (fun d _ => ⟨α_ (fundamental s) (weylSeq hℓ hs d) (weylSeq hℓ hs b)⟩)
    (finrank_hom_weylSeq_fundamental_tensor hℓ hs K hK) a c ha hc
  exact h.trans (if_congr (by omega) rfl rfl)

/-- The fusion rules of SU(2) at level `K`, with the condition on `c` in the form
`|a - b| ≤ c ≤ min (a + b, 2 K - a - b)` and `c ≡ a + b` modulo `2`. -/
theorem finrank_hom_weylSeq_tensor' (K : ℕ) (hK : K + 2 = ℓ) (a b c : ℕ) (ha : a ≤ K)
    (hb : b ≤ K) (hc : c ≤ K) :
    Module.finrank k (weylSeq hℓ hs c ⟶ weylSeq hℓ hs a ⊗ weylSeq hℓ hs b) =
      if |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
          (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (K : ℤ) - (a : ℤ) - (b : ℤ)) ∧
          (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2] then 1 else 0 :=
  (finrank_hom_weylSeq_tensor hℓ hs K hK a b c ha hb hc).trans
    (if_congr (fusion_cond_iff K a b c).symm rfl rfl)

/-- For `a, b ≤ K`, `K + 2 = ℓ`, the object `W_a ⊗ W_b` is the direct sum of the objects `W_c`,
each taken once, over the `c` with `|a - b| ≤ c ≤ min (a + b, 2 K - a - b)` and `c ≡ a + b`
modulo `2`: it is isomorphic to the vertex of a bilimit bicone over these objects. -/
theorem exists_bicone_weylSeq_tensor (K : ℕ) (hK : K + 2 = ℓ) (a b : ℕ) (ha : a ≤ K)
    (hb : b ≤ K) :
    ∃ B : Bicone
        (fun c : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
            (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (K : ℤ) - (a : ℤ) - (b : ℤ)) ∧
            (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} => weylSeq hℓ hs c.1),
      Nonempty B.IsBilimit ∧ Nonempty (weylSeq hℓ hs a ⊗ weylSeq hℓ hs b ≅ B.pt) := by
  classical
  obtain ⟨D⟩ := nonempty_decomposition_weylSeq hℓ hs K hK (weylSeq hℓ hs a ⊗ weylSeq hℓ hs b)
  obtain ⟨B, hB, ⟨hbil⟩⟩ := D.exists_bicone_of_finrank (k := k)
    (homOrthogonal_weylSeq hℓ hs K hK) (fun i f => end_weylSeq hℓ hs i f)
    (id_weylSeq_ne_zero hℓ hs K hK)
    (fun i : Fin (K + 1) => |(a : ℤ) - (b : ℤ)| ≤ ((i : ℕ) : ℤ) ∧
      ((i : ℕ) : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (K : ℤ) - (a : ℤ) - (b : ℤ)) ∧
      ((i : ℕ) : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2])
    (fun i => (finrank_hom_weylSeq_tensor' hℓ hs K hK a b i ha hb
      (by have := i.2; omega)).trans (if_congr Iff.rfl rfl rfl))
  let e : {c : ℕ // |(a : ℤ) - (b : ℤ)| ≤ (c : ℤ) ∧
        (c : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (K : ℤ) - (a : ℤ) - (b : ℤ)) ∧
        (c : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} ≃
      {i : Fin (K + 1) // |(a : ℤ) - (b : ℤ)| ≤ ((i : ℕ) : ℤ) ∧
        ((i : ℕ) : ℤ) ≤ min ((a : ℤ) + (b : ℤ)) (2 * (K : ℤ) - (a : ℤ) - (b : ℤ)) ∧
        ((i : ℕ) : ℤ) ≡ (a : ℤ) + (b : ℤ) [ZMOD 2]} :=
    { toFun := fun c => ⟨⟨c.1, by
        have h := c.2.2.1
        rw [le_min_iff] at h
        omega⟩, c.2⟩
      invFun := fun i => ⟨i.1.1, i.2⟩
      left_inv := fun c => rfl
      right_inv := fun i => rfl }
  exact ⟨B.whisker e, ⟨(B.whiskerIsBilimitIff e).symm hbil⟩, ⟨eqToIso hB.symm⟩⟩

end VerlindeCat

end QuantumSl2
