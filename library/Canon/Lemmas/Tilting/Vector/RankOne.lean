/-
The fusion rules of a quantum group of rank one at a root of unity, and products with the vector
representation of so(3).
-/
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Semisimple.PieriRecursion
import Canon.Lemmas.Tilting.Vector.Family

/-!
# Quantum groups of rank one

* `Tilting.fusionCoeff_of_rank_one`: the fusion rules of the quantum group of rank one at every root
  of unity.
* `Tilting.exists_isVectorFamily_of_rank_one`: products with the vector representation of `so(3)`.
-/

open Matrix

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory CartanDatum
open ClassicalSeries (B D)
open StandardCoordinates

variable {C : CartanDatum (Fin 1)} {ζ : ℂˣ}

/-- A Cartan datum of rank one is of type `C`, with the standard coordinate as the weight. -/
theorem exists_standardCoordinates_of_rank_one (C : CartanDatum (Fin 1)) :
    ∃ hcartan : C.cartan = ClassicalSeries.C.cartanMatrix 1,
      ∀ v, (ofSeries (S := .C) (n := 1) (by decide) le_rfl hcartan).weight v = v := by
  have hcartan : C.cartan = ClassicalSeries.C.cartanMatrix 1 := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    rw [C.cartan_diag]
    exact (CartanMatrix.C_diag 1 i).symm
  have hS : ClassicalSeries.C ≠ .A := by decide
  have hn : ClassicalSeries.C.minParam ≤ 1 := le_rfl
  let K : C.StandardCoordinates 1 := ofSeries (S := .C) hS hn hcartan
  refine ⟨hcartan, fun v => funext fun i => ?_⟩
  obtain rfl := Subsingleton.elim (0 : Fin 1) i
  have h := K.weight_apply_mul v 0
  have h1 : K.root 0 ⬝ᵥ K.root 0 = 4 :=
    ClassicalSeries.simpleRoot_dotProduct_self_last (S := .C) (i := (0 : Fin 1)) hS hn rfl
  have h2 : K.root 0 ⬝ᵥ v = 2 * v 0 :=
    ClassicalSeries.simpleRoot_dotProduct_last (S := .C) (Or.inr rfl) (i := (0 : Fin 1)) rfl v
  rw [h1, h2] at h
  change K.weight v 0 = v 0
  omega

/-- The Weyl alcove of rank one. -/
theorem mem_alcove_iff_of_rank_one {C : CartanDatum (Fin 1)} (hC : C.IsSimple) {ℓ : ℕ}
    {v : Fin 1 → ℤ} : v ∈ C.alcove ℓ ↔ 0 ≤ v 0 ∧ v 0 + 1 < ℓ := by
  obtain ⟨hcartan, hK⟩ := exists_standardCoordinates_of_rank_one C
  have h := weight_mem_alcove_iff_typeC_one hcartan hC ℓ v
  rw [hK] at h
  refine h.trans (and_congr_left fun _ => ?_)
  have h2 : ∀ i : Fin 1, ClassicalSeries.C.simpleRoot 1 i ⬝ᵥ v = 2 * v 0 := fun i => by
    obtain rfl := Subsingleton.elim 0 i
    exact ClassicalSeries.simpleRoot_dotProduct_last (S := .C) (Or.inr rfl) (i := (0 : Fin 1)) rfl v
  exact ⟨fun h => by have := (h2 0).symm ▸ h (0 : Fin 1); omega,
    fun h i => (mul_nonneg zero_le_two h).trans_eq (h2 i).symm⟩

/-- **The fusion rules in rank one.**  For weights `x`, `y`, `z` of the Weyl alcove at the order `ℓ`
of `ζ ^ 2` the simple object of highest weight `z` is a summand of the product of those of `x` and
`y` when `x`, `y`, `z` satisfy the triangle inequalities and `x + y + z` is even and at most
`2 ℓ - 4`; it then has multiplicity one. -/
theorem fusionCoeff_of_rank_one (hC : C.IsSimple) (h1 : (fun _ => 1) ∈ C.alcove (orderOf (ζ ^ 2)))
    {x y z : Fin 1 → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) (hy : y ∈ C.alcove (orderOf (ζ ^ 2)))
    (hz : z ∈ C.alcove (orderOf (ζ ^ 2)))
    {X Y Z : quantumGroupCategory C ζ} (hX : quantumGroupCategory.HasHighestWeight C ζ x X)
    (hY : quantumGroupCategory.HasHighestWeight C ζ y Y)
    (hZ : quantumGroupCategory.HasHighestWeight C ζ z Z) :
    TensorCat.fusionCoeff ℂ X Y Z =
      if x 0 ≤ y 0 + z 0 ∧ y 0 ≤ x 0 + z 0 ∧ z 0 ≤ x 0 + y 0 ∧
        x 0 + y 0 + z 0 + 4 ≤ 2 * orderOf (ζ ^ 2) ∧ 2 ∣ x 0 + y 0 + z 0 then 1 else 0 := by
  classical
  have hS : ClassicalSeries.C ≠ .A := by decide
  have hn : ClassicalSeries.C.minParam ≤ 1 := le_rfl
  obtain ⟨hcartan, hK⟩ := exists_standardCoordinates_of_rank_one C
  let K : C.StandardCoordinates 1 := ofSeries (S := .C) hS hn hcartan
  replace hK : ∀ v, K.weight v = v := hK
  have hal : ∀ v : Fin 1 → ℤ, v ∈ C.alcove (orderOf (ζ ^ 2)) ↔
      0 ≤ v 0 ∧ v 0 + 1 < orderOf (ζ ^ 2) := fun v => mem_alcove_iff_of_rank_one hC
  have hω : K.weight (Pi.single 0 1) ∈ C.alcove (orderOf (ζ ^ 2)) := by
    rw [hK, hal]
    exact (hal fun _ => 1).1 h1
  obtain ⟨L, hL⟩ := exists_isVectorFamily_of_ne_B (S := .C) (n := 1) (ζ := ζ) hS (by decide) hn
    hcartan hC one_pos hω
  obtain ⟨hF, T, hT, -, hsurj, -⟩ := quantumGroupCategory.exists_simple_family hC ζ h1
  have hℓ := ((hal _).1 h1).2
  obtain ⟨k, hk⟩ : ∃ k, orderOf (ζ ^ 2) = k + 2 := ⟨orderOf (ζ ^ 2) - 2, by omega⟩
  -- the simple objects by natural numbers
  let W : ℕ → quantumGroupCategory C ζ := fun i => L fun _ => i
  have hmem : ∀ i : Fin (k + 1), K.weight (fun _ => ((i : ℕ) : ℤ)) ∈ C.alcove (orderOf (ζ ^ 2)) :=
    fun i => by
      rw [hK, hal]
      have := i.isLt
      omega
  have hsimple : ∀ i : Fin (k + 1), Simple (W i) := fun i => hL.simple _ (hmem i)
  have hinj : ∀ i j : Fin (k + 1), Nonempty (W i ≅ W j) → i = j := fun i j h =>
    Fin.ext (by exact_mod_cast congrFun (hL.eq_of_iso _ _ (hmem i) (hmem j) h) 0)
  -- a weight of the alcove as a natural number
  have hnat : ∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∃ i ≤ k, x = fun _ => (i : ℤ) := fun x hx => by
    have h := (hal x).1 hx
    refine ⟨(x 0).toNat, by omega, funext fun j => ?_⟩
    obtain rfl := Subsingleton.elim 0 j
    exact (Int.toNat_of_nonneg h.1).symm
  have hiso : ∀ {i : ℕ}, i ≤ k → ∀ {A : quantumGroupCategory C ζ},
      quantumGroupCategory.HasHighestWeight C ζ (fun _ => (i : ℤ)) A → Nonempty (A ≅ W i) :=
    fun {i} hi A hA => hA.nonempty_iso hC ζ
      (hK (fun _ => (i : ℤ)) ▸ hL.hasHighestWeight _ (hmem ⟨i, Nat.lt_succ_of_le hi⟩))
  have hsurj' : ∀ A : quantumGroupCategory C ζ, Simple A → ∃ i : Fin (k + 1), Nonempty (A ≅ W i) :=
    fun A hA => by
      obtain ⟨x, hx, ⟨e⟩⟩ := hsurj A hA
      obtain ⟨i, hi, rfl⟩ := hnat x hx
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, hiso hi ⟨_, (hT _ hx).1, ⟨e⟩⟩⟩
  obtain ⟨a, ha, rfl⟩ := hnat x hx
  obtain ⟨b, hb, rfl⟩ := hnat y hy
  obtain ⟨c, hc, rfl⟩ := hnat z hz
  obtain ⟨eX⟩ := hiso ha hX
  obtain ⟨eY⟩ := hiso hb hY
  obtain ⟨eZ⟩ := hiso hc hZ
  obtain ⟨e0⟩ := hL.unit
  have he : (Pi.single ⟨0, one_pos⟩ 1 : Fin 1 → ℤ) = fun _ => ((1 : ℕ) : ℤ) := funext fun j => by
    obtain rfl := Subsingleton.elim 0 j
    rfl
  have hF : ∀ c d : ℕ, c ≤ k → d ≤ k →
      Module.finrank ℂ (W c ⟶ W d ⊗ W 1) = if c = d + 1 ∨ c + 1 = d then 1 else 0 := by
    intro c d hc hd
    have h := hL.finrank_hom _ _ (hmem ⟨d, Nat.lt_succ_of_le hd⟩) (hmem ⟨c, Nat.lt_succ_of_le hc⟩)
    rw [he] at h
    refine h.trans ?_
    have hiff : (∃ v : Fin 1 → ℤ, v ⬝ᵥ v = 1 ∧ (fun _ => (c : ℤ)) = (fun _ => (d : ℤ)) + v) ↔
        c = d + 1 ∨ c + 1 = d := by
      constructor
      · rintro ⟨v, hv, hcd⟩
        obtain ⟨l, u, rfl⟩ := dotProduct_self_eq_one_iff.1 hv
        have h1 := congrFun hcd l
        rw [Pi.add_apply, Pi.single_eq_same] at h1
        rcases Int.units_eq_one_or u with rfl | rfl
        · rw [Units.val_one] at h1
          omega
        · rw [Units.val_neg, Units.val_one] at h1
          omega
      · rintro (rfl | rfl)
        · exact ⟨Pi.single 0 1, dotProduct_self_eq_one_iff.2 ⟨0, 1, rfl⟩, funext fun j => by
            obtain rfl := Subsingleton.elim 0 j
            simp⟩
        · exact ⟨Pi.single 0 (-1), dotProduct_self_eq_one_iff.2 ⟨0, -1, rfl⟩, funext fun j => by
            obtain rfl := Subsingleton.elim 0 j
            simp⟩
    simp only [Set.mem_empty_iff_false, and_false, or_false, hiff]
  have h := Semisimple.finrank_hom_of_pieri (K := ℂ) k W
    (FSymbol.homOrthogonal_of_simple (k := ℂ) _ hsimple hinj)
    (fun i f => have := hsimple i; FSymbol.exists_eq_smul_id_of_simple (W i) f)
    (fun i => have := hsimple i; id_nonzero (W i))
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) _ hsurj')
    (tensorRight (W 1)) (tensorLeft (W a)) a ha
    ⟨whiskerLeftIso (W a) e0.symm ≪≫ ρ_ (W a)⟩ ⟨Iso.refl _⟩
    (fun b _ => ⟨(α_ (W a) (W b) (W 1)).symm⟩) hF b c hb hc
  rw [TensorCat.fusionCoeff]
  refine ((Linear.homCongr ℂ eZ (tensorIso eX eY)).finrank_eq.trans h).trans ?_
  refine if_congr ?_ rfl rfl
  simp only
  omega

/-- **Products with the vector representation of `so(3)`**, whose highest weight is the root: the
weights of the summands of `L x ⊗ V` are `x ± 1` and `x`, the latter not for `x = 0` and for the
greatest weight `x` of the alcove if this has the weight `ℓ - 2`. -/
theorem exists_isVectorFamily_of_rank_one (hC : C.IsSimple) (K : C.StandardCoordinates 1)
    (hK : ∀ v i, K.weight v i = 2 * v 0)
    (hω : K.weight (Pi.single 0 1) ∈ C.alcove (orderOf (ζ ^ 2))) :
    ∃ L, IsVectorFamily ζ K (Pi.single 0 1) {x | x 0 ≠ 0 ∧ 2 * x 0 + 2 ≠ orderOf (ζ ^ 2)} L := by
  classical
  have hext : ∀ {v w : Fin 1 → ℤ}, v = w ↔ v 0 = w 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun j => by rwa [Subsingleton.elim j 0]⟩
  have hinj : Function.Injective K.weight := fun v w h => hext.2 (by
    have h1 := congrFun h 0
    rw [hK, hK] at h1
    omega)
  refine exists_isVectorFamily K hC hinj hω fun x hx z hz Tx Te Tz hTx hTe hTz => ?_
  have hω' := (mem_alcove_iff_of_rank_one hC).1 hω
  have hx' := (mem_alcove_iff_of_rank_one hC).1 hx
  have hz' := (mem_alcove_iff_of_rank_one hC).1 hz
  rw [hK, Pi.single_eq_same] at hω'
  rw [hK] at hx'
  have h1 : (fun _ : Fin 1 => (1 : ℤ)) ∈ C.alcove (orderOf (ζ ^ 2)) :=
    (mem_alcove_iff_of_rank_one hC).2 ⟨zero_le_one, by omega⟩
  refine (fusionCoeff_of_rank_one hC h1 hx hω hz ⟨_, hTx, ⟨Iso.refl _⟩⟩ ⟨_, hTe, ⟨Iso.refl _⟩⟩
    ⟨_, hTz, ⟨Iso.refl _⟩⟩).trans ?_
  have hiff : (∃ v : Fin 1 → ℤ, v ⬝ᵥ v = 1 ∧ z = K.weight x + K.weight v) ↔
      z 0 = 2 * x 0 + 2 ∨ z 0 = 2 * x 0 - 2 := by
    constructor
    · rintro ⟨v, hv, hz⟩
      obtain ⟨l, u, rfl⟩ := dotProduct_self_eq_one_iff.1 hv
      obtain rfl := Subsingleton.elim 0 l
      have h := congrFun hz 0
      rw [Pi.add_apply, hK, hK, Pi.single_eq_same] at h
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · refine ⟨Pi.single 0 1, dotProduct_self_eq_one_iff.2 ⟨0, 1, rfl⟩, hext.2 ?_⟩
        rw [Pi.add_apply, hK, hK, Pi.single_eq_same, h]
        rfl
      · refine ⟨Pi.single 0 (-1), dotProduct_self_eq_one_iff.2 ⟨0, -1, rfl⟩, hext.2 ?_⟩
        rw [Pi.add_apply, hK, hK, Pi.single_eq_same, h]
        rfl
  have hiff2 : z = K.weight x ↔ z 0 = 2 * x 0 := by
    rw [hext, hK]
  simp only [hiff, hiff2, hK, Set.mem_ofPred_eq, Pi.single_eq_same]
  refine if_congr ?_ rfl rfl
  omega

end Tilting
