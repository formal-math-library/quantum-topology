import Canon.Lemmas.Soergel.Symmetrizer.WordAction
import Canon.Lemmas.Soergel.CrossingChange
import Canon.Lemmas.Soergel.TensorTwist

/-!
# Lifting chain maps through crossing changes

Let `C ⊗ (σ_{i₁} ⋯ σ_{i_r} · W)` be the tensor product of a complex `C` with the action of a
positive braid word on a complex `W`.  The crossing changes `F(σ_i) → F(σ_i⁻¹)` of the letters,
applied one at a time from the last letter to the first, give a chain map `Φ` to the complex
`C ⊗ (σ_{i₁}⁻¹ ⋯ σ_{i_r}⁻¹ · W)` of the word of inverse letters.  The main result of this file,
`Soergel.exists_lift_crossingChange`, is the obstruction theory of this map: a chain map
`g` from the first complex to a complex `T` factors through `Φ` up to homotopy as soon as the
chain maps to `T`, of the next homological degree, from the mapping cones of the single crossing
changes are all null-homotopic; and `P ⊗ Φ` is a homotopy equivalence as soon as `P` tensored
with these mapping cones is contractible.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- Tensoring on the left with the identity of a fixed complex respects composition. -/
theorem tensorMap_id_comp (P : BimoduleComplex k n) {M N Q : BimoduleComplex k n}
    (g : N.carrier →ₗ[k] Q.carrier) (f : M.carrier →ₗ[k] N.carrier)
    (hg : ∀ i m, g (N.xl i m) = Q.xl i (g m)) (hf : ∀ i m, f (M.xl i m) = N.xl i (f m))
    (hgf : ∀ i m, (g ∘ₗ f) (M.xl i m) = Q.xl i ((g ∘ₗ f) m)) :
    tensorMap (LinearMap.id : P.carrier →ₗ[k] P.carrier) (g ∘ₗ f) (fun _ _ => rfl) hgf =
      tensorMap LinearMap.id g (fun _ _ => rfl) hg ∘ₗ
        tensorMap LinearMap.id f (fun _ _ => rfl) hf :=
  tensor_ext P M fun p m => by
    simp only [LinearMap.comp_apply, tensorMap_tmul, LinearMap.id_coe, id_eq]

end BimoduleComplex

section WordCone

variable {A B : BimoduleComplex k n}

/-- The action of a braid word on a chain map: there is a chain map `w · A → w · B` whose
mapping cone is the action of the word on the mapping cone of the given map `A → B`, up to
homotopy equivalence. -/
theorem exists_mcone_wordTensor (w : List (Fin (n - 1) × Bool)) {f : A.carrier →ₗ[k] B.carrier}
    (hf : IsChainMap A B 0 0 f) :
    ∃ (Φ : (wordTensor w A).carrier →ₗ[k] (wordTensor w B).carrier)
      (hΦ : IsChainMap (wordTensor w A) (wordTensor w B) 0 0 Φ),
      HtpyEquiv (mcone Φ hΦ) (wordTensor w (mcone f hf)) := by
  induction w with
  | nil => exact ⟨f, hf, HtpyEquiv.refl _⟩
  | cons x w ih =>
    obtain ⟨Φ, hΦ, h⟩ := ih
    exact ⟨tensorMap LinearMap.id Φ (fun _ _ => rfl) hΦ.xl, hΦ.tensorLeft _,
      (tensor_mcone_htpyEquiv _ hΦ).symm.trans ((HtpyEquiv.refl _).tensor h)⟩

/-- The same with a further complex tensored on the left: there is a chain map
`C ⊗ (w · A) → C ⊗ (w · B)` whose mapping cone is `C ⊗ (w · Cone(f))`, up to homotopy
equivalence. -/
theorem exists_mcone_tensor_wordTensor (C : BimoduleComplex k n) (w : List (Fin (n - 1) × Bool))
    {f : A.carrier →ₗ[k] B.carrier} (hf : IsChainMap A B 0 0 f) :
    ∃ (Φ : (C.tensor (wordTensor w A)).carrier →ₗ[k] (C.tensor (wordTensor w B)).carrier)
      (hΦ : IsChainMap (C.tensor (wordTensor w A)) (C.tensor (wordTensor w B)) 0 0 Φ),
      HtpyEquiv (mcone Φ hΦ) (C.tensor (wordTensor w (mcone f hf))) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_mcone_wordTensor w hf
  exact ⟨tensorMap LinearMap.id Φ (fun _ _ => rfl) hΦ.xl, hΦ.tensorLeft _,
    (tensor_mcone_htpyEquiv _ hΦ).symm.trans ((HtpyEquiv.refl _).tensor h)⟩

end WordCone

/-- The positive word with the given letters. -/
def posWord (u : List (Fin (n - 1))) : List (Fin (n - 1) × Bool) := u.map fun i => (i, true)

/-- The word of the inverses of the given letters, in the same order. -/
def negWord (u : List (Fin (n - 1))) : List (Fin (n - 1) × Bool) := u.map fun i => (i, false)

theorem posWord_append (u v : List (Fin (n - 1))) : posWord (u ++ v) = posWord u ++ posWord v :=
  List.map_append

theorem negWord_append (u v : List (Fin (n - 1))) : negWord (u ++ v) = negWord u ++ negWord v :=
  List.map_append

theorem wordTensor_posWord_append_singleton (u : List (Fin (n - 1))) (x : Fin (n - 1))
    (W : BimoduleComplex k n) :
    wordTensor (posWord (u ++ [x])) W = wordTensor (posWord u) ((positiveEH k n x).tensor W) := by
  rw [posWord_append, wordTensor_append]
  rfl

theorem wordTensor_negWord_append_singleton (u : List (Fin (n - 1))) (x : Fin (n - 1))
    (W : BimoduleComplex k n) :
    wordTensor (negWord (u ++ [x])) W = wordTensor (negWord u) ((negativeEH k n x).tensor W) := by
  rw [negWord_append, wordTensor_append]
  rfl

/-- **Lifting through crossing changes.** Let `u` be a list of crossings, `C`, `W`, `T`, `P`
complexes. Suppose that for every splitting `u = u₁ ++ x :: u₂` the chain maps of bidegree
`(a, b + 1)` to `T` from the complex `C ⊗ (u₁⁺ · (Cone(χ_x) ⊗ (u₂⁻ · W)))` are null-homotopic,
where `χ_x` is the crossing change at `x`, `u₁⁺` the positive word and `u₂⁻` the word of inverse
letters, and that `P` tensored with this complex is contractible. Then every chain map
`g : C ⊗ (u⁺ · W) → T` of bidegree `(a, b)` factors up to homotopy as `g' ∘ Φ` through a chain
map `Φ : C ⊗ (u⁺ · W) → C ⊗ (u⁻ · W)` for which `P ⊗ Φ` is a homotopy equivalence. -/
theorem exists_lift_crossingChange (P C T : BimoduleComplex k n) {a b : ℤ}
    (u : List (Fin (n - 1))) :
    ∀ W : BimoduleComplex k n,
      (∀ u₁ x u₂, u = u₁ ++ x :: u₂ → NullHom (C.tensor (wordTensor (posWord u₁)
        ((crossingCone k n x).tensor (wordTensor (negWord u₂) W)))) T a (b + 1)) →
      (∀ u₁ x u₂, u = u₁ ++ x :: u₂ → Contractible (P.tensor (C.tensor (wordTensor (posWord u₁)
        ((crossingCone k n x).tensor (wordTensor (negWord u₂) W)))))) →
      ∀ g : (C.tensor (wordTensor (posWord u) W)).carrier →ₗ[k] T.carrier,
        IsChainMap (C.tensor (wordTensor (posWord u) W)) T a b g →
        ∃ (Φ : (C.tensor (wordTensor (posWord u) W)).carrier →ₗ[k]
            (C.tensor (wordTensor (negWord u) W)).carrier)
          (hΦ : IsChainMap (C.tensor (wordTensor (posWord u) W))
            (C.tensor (wordTensor (negWord u) W)) 0 0 Φ)
          (g' : (C.tensor (wordTensor (negWord u) W)).carrier →ₗ[k] T.carrier),
          IsChainMap (C.tensor (wordTensor (negWord u) W)) T a b g' ∧
          IsNullHtpy (C.tensor (wordTensor (posWord u) W)) T a b (g' ∘ₗ Φ - g) ∧
          IsHtpyEquivMap (P.tensor (C.tensor (wordTensor (posWord u) W)))
            (P.tensor (C.tensor (wordTensor (negWord u) W)))
            (tensorMap LinearMap.id Φ (fun _ _ => rfl) hΦ.xl) := by
  induction u using List.reverseRecOn with
  | nil =>
    intro W _ _ g hg
    have key : ∀ g : (C.tensor W).carrier →ₗ[k] T.carrier, IsChainMap (C.tensor W) T a b g →
        ∃ (Φ : (C.tensor W).carrier →ₗ[k] (C.tensor W).carrier)
          (hΦ : IsChainMap (C.tensor W) (C.tensor W) 0 0 Φ)
          (g' : (C.tensor W).carrier →ₗ[k] T.carrier),
          IsChainMap (C.tensor W) T a b g' ∧ IsNullHtpy (C.tensor W) T a b (g' ∘ₗ Φ - g) ∧
          IsHtpyEquivMap (P.tensor (C.tensor W)) (P.tensor (C.tensor W))
            (tensorMap LinearMap.id Φ (fun _ _ => rfl) hΦ.xl) := fun g hg => by
      refine ⟨LinearMap.id, IsChainMap.id _, g, hg, ?_, ?_⟩
      · rw [LinearMap.comp_id, sub_self]
        exact IsNullHtpy.zero _ _ _ _
      · rw [tensorMap_id]
        exact IsHtpyEquivMap.refl _
    exact key g hg
  | append_singleton u x ih =>
    intro W H1 H2
    rw [wordTensor_posWord_append_singleton, wordTensor_negWord_append_singleton]
    intro g hg
    -- the crossing change at the last letter
    have hχ : IsChainMap ((positiveEH k n x).tensor W) ((negativeEH k n x).tensor W) 0 0
        (tensorMap (crossingChange k n x) LinearMap.id (crossingChange_isChainMap k n x).xr
          (fun _ _ => rfl)) :=
      (crossingChange_isChainMap k n x).tensorRight W
    obtain ⟨Φ₁, hΦ₁, hcone⟩ := exists_mcone_tensor_wordTensor C (posWord u) hχ
    have hcone' : HtpyEquiv (mcone Φ₁ hΦ₁) (C.tensor (wordTensor (posWord u)
        ((crossingCone k n x).tensor (wordTensor (negWord []) W)))) :=
      hcone.trans ((HtpyEquiv.refl C).tensor (HtpyEquiv.wordTensor _
        (mcone_tensor_htpyEquiv (crossingChange_isChainMap k n x) W).symm))
    obtain ⟨g₁, hg₁, hlift₁⟩ := exists_lift_of_nullHom_mcone hΦ₁ hg
      (NullHom.of_htpyEquiv_left hcone'.symm (H1 u x [] rfl))
    have hP₁ : IsHtpyEquivMap (P.tensor (C.tensor (wordTensor (posWord u)
        ((positiveEH k n x).tensor W)))) (P.tensor (C.tensor (wordTensor (posWord u)
        ((negativeEH k n x).tensor W)))) (tensorMap LinearMap.id Φ₁ (fun _ _ => rfl) hΦ₁.xl) :=
      IsHtpyEquivMap.of_contractible_mcone (hΦ₁.tensorLeft P)
        (Contractible.of_htpyEquiv (tensor_mcone_htpyEquiv P hΦ₁)
          (Contractible.of_htpyEquiv ((HtpyEquiv.refl P).tensor hcone'.symm) (H2 u x [] rfl)))
    -- the crossing changes at the other letters
    have H1' : ∀ u₁ y u₂, u = u₁ ++ y :: u₂ → NullHom (C.tensor (wordTensor (posWord u₁)
        ((crossingCone k n y).tensor (wordTensor (negWord u₂) ((negativeEH k n x).tensor W)))))
        T a (b + 1) := fun u₁ y u₂ h => by
      rw [← wordTensor_negWord_append_singleton]
      exact H1 u₁ y (u₂ ++ [x]) (by rw [h]; simp)
    have H2' : ∀ u₁ y u₂, u = u₁ ++ y :: u₂ → Contractible (P.tensor (C.tensor
        (wordTensor (posWord u₁) ((crossingCone k n y).tensor
          (wordTensor (negWord u₂) ((negativeEH k n x).tensor W)))))) := fun u₁ y u₂ h => by
      rw [← wordTensor_negWord_append_singleton]
      exact H2 u₁ y (u₂ ++ [x]) (by rw [h]; simp)
    obtain ⟨Φ₂, hΦ₂, g', hg', hlift₂, hP₂⟩ := ih _ H1' H2' g₁ hg₁
    have hΦ : IsChainMap (C.tensor (wordTensor (posWord u) ((positiveEH k n x).tensor W)))
        (C.tensor (wordTensor (negWord u) ((negativeEH k n x).tensor W))) 0 0 (Φ₂ ∘ₗ Φ₁) :=
      (hΦ₂.comp hΦ₁).congr_deg (add_zero 0) (add_zero 0)
    refine ⟨Φ₂ ∘ₗ Φ₁, hΦ, g', hg', ?_, ?_⟩
    · have h1 : IsNullHtpy (C.tensor (wordTensor (posWord u) ((positiveEH k n x).tensor W))) T a b
          ((g' ∘ₗ Φ₂ - g₁) ∘ₗ Φ₁) :=
        (hlift₂.comp_right hΦ₁).congr_deg (zero_add a) (zero_add b)
      have h2 : g' ∘ₗ Φ₂ ∘ₗ Φ₁ - g = (g' ∘ₗ Φ₂ - g₁) ∘ₗ Φ₁ + (g₁ ∘ₗ Φ₁ - g) := by
        ext m
        simp
      rw [h2]
      exact h1.add hlift₁
    · rw [tensorMap_id_comp P Φ₂ Φ₁ hΦ₂.xl hΦ₁.xl]
      exact hP₂.comp hP₁

section Obstruction

variable {A B : BimoduleComplex k n}

/-- The action of a braid word on a twisted direct sum is the twisted direct sum of the actions,
up to homotopy equivalence. -/
theorem exists_htpyEquiv_wordTensor_twist (w : List (Fin (n - 1) × Bool)) (φ : TwistMap A B) :
    ∃ φ' : TwistMap (wordTensor w A) (wordTensor w B),
      HtpyEquiv (wordTensor w (twist A B φ)) (twist (wordTensor w A) (wordTensor w B) φ') := by
  induction w with
  | nil => exact ⟨φ, HtpyEquiv.refl _⟩
  | cons x w ih =>
    obtain ⟨φ', h⟩ := ih
    exact ⟨φ'.tensorLeft _, ((HtpyEquiv.refl _).tensor h).trans (HtpyEquiv.tensor_twist _ φ')⟩

/-- Chain maps out of `C ⊗ (w · (A ⊕ B, φ))` are all null-homotopic as soon as those out of
`C ⊗ (w · A)` and out of `C ⊗ (w · B)` are. -/
theorem NullHom.tensor_wordTensor_twist_left (C : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (φ : TwistMap A B) {T : BimoduleComplex k n} {a b : ℤ}
    (hA : NullHom (C.tensor (wordTensor w A)) T a b)
    (hB : NullHom (C.tensor (wordTensor w B)) T a b) :
    NullHom (C.tensor (wordTensor w (twist A B φ))) T a b := by
  obtain ⟨φ', h⟩ := exists_htpyEquiv_wordTensor_twist w φ
  exact NullHom.of_htpyEquiv_left ((HtpyEquiv.refl C).tensor h).symm
    (NullHom.tensor_twist_left φ' hA hB)

/-- The complex `P ⊗ (C ⊗ (w · (A ⊕ B, φ)))` is contractible as soon as `P ⊗ (C ⊗ (w · A))` and
`P ⊗ (C ⊗ (w · B))` are. -/
theorem Contractible.tensor_tensor_wordTensor_twist (P C : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (φ : TwistMap A B)
    (hA : Contractible (P.tensor (C.tensor (wordTensor w A))))
    (hB : Contractible (P.tensor (C.tensor (wordTensor w B)))) :
    Contractible (P.tensor (C.tensor (wordTensor w (BimoduleComplex.twist A B φ)))) := by
  obtain ⟨φ', h⟩ := exists_htpyEquiv_wordTensor_twist w φ
  refine Contractible.of_htpyEquiv ((HtpyEquiv.refl P).tensor
    (((HtpyEquiv.refl C).tensor h).trans (HtpyEquiv.tensor_twist C φ'))).symm ?_
  exact Contractible.tensor_twist (φ'.tensorLeft C) hA hB

/-- A shift of the regular bimodule inside the action of a braid word can be taken out. -/
theorem htpyEquiv_tensor_wordTensor_shift_regular_tensor (C : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (V : BimoduleComplex k n) (a b : ℤ) :
    HtpyEquiv (C.tensor (wordTensor w (((regular k n).shift a b).tensor V)))
      ((C.tensor (wordTensor w V)).shift a b) :=
  ((HtpyEquiv.refl C).tensor ((HtpyEquiv.wordTensor w
    (HtpyEquiv.shiftRegularTensor V a b)).trans (htpyEquiv_wordTensor_shift V w a b))).trans
    (HtpyEquiv.tensorShift C _ a b)

/-- The mapping cone of a crossing change inside the action of a braid word, as a twisted direct
sum of two shifts of the regular bimodule. -/
theorem htpyEquiv_wordTensor_crossingCone_tensor (w : List (Fin (n - 1) × Bool)) (x : Fin (n - 1))
    (V : BimoduleComplex k n) :
    HtpyEquiv (wordTensor w ((crossingCone k n x).tensor V))
      (wordTensor w (twist (((regular k n).shift 1 (-1)).tensor V)
        (((regular k n).shift (-1) 0).tensor V) ((diffTwist k n x).tensorRight V))) :=
  HtpyEquiv.wordTensor w (((htpyEquiv_crossingCone k n x).tensor (HtpyEquiv.refl V)).trans
    (HtpyEquiv.twist_tensor (diffTwist k n x) V))

/-- Chain maps of bidegree `(a, b)` out of `C ⊗ (w · (Cone(χ_x) ⊗ V))`, for the crossing change
`χ_x`, are all null-homotopic as soon as the chain maps out of `C ⊗ (w · V)` of the bidegrees
`(a + 1, b - 1)` and `(a - 1, b)` are. -/
theorem nullHom_tensor_wordTensor_crossingCone (C : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (x : Fin (n - 1)) (V : BimoduleComplex k n)
    {T : BimoduleComplex k n} {a b : ℤ}
    (h1 : NullHom (C.tensor (wordTensor w V)) T (a + 1) (b - 1))
    (h2 : NullHom (C.tensor (wordTensor w V)) T (a - 1) b) :
    NullHom (C.tensor (wordTensor w ((crossingCone k n x).tensor V))) T a b := by
  refine NullHom.of_htpyEquiv_left ((HtpyEquiv.refl C).tensor
    (htpyEquiv_wordTensor_crossingCone_tensor w x V)).symm ?_
  refine NullHom.tensor_wordTensor_twist_left C w _ ?_ ?_
  · refine NullHom.of_htpyEquiv_left
      (htpyEquiv_tensor_wordTensor_shift_regular_tensor C w V 1 (-1)).symm ?_
    exact NullHom.shift_left_iff.2 (h1.congr_deg rfl (sub_eq_add_neg b 1))
  · refine NullHom.of_htpyEquiv_left
      (htpyEquiv_tensor_wordTensor_shift_regular_tensor C w V (-1) 0).symm ?_
    exact NullHom.shift_left_iff.2 (h2.congr_deg (sub_eq_add_neg a 1) (add_zero b).symm)

/-- The complex `P ⊗ (C ⊗ (w · (Cone(χ_x) ⊗ V)))`, for the crossing change `χ_x`, is
contractible as soon as `P ⊗ (C ⊗ (w · V))` is. -/
theorem contractible_tensor_tensor_wordTensor_crossingCone (P C : BimoduleComplex k n)
    (w : List (Fin (n - 1) × Bool)) (x : Fin (n - 1)) (V : BimoduleComplex k n)
    (h : Contractible (P.tensor (C.tensor (wordTensor w V)))) :
    Contractible (P.tensor (C.tensor (wordTensor w ((crossingCone k n x).tensor V)))) := by
  have hshift : ∀ a b : ℤ, Contractible (P.tensor (C.tensor
      (wordTensor w (((regular k n).shift a b).tensor V)))) := fun a b =>
    Contractible.of_htpyEquiv (((HtpyEquiv.refl P).tensor
      (htpyEquiv_tensor_wordTensor_shift_regular_tensor C w V a b)).trans
      (HtpyEquiv.tensorShift P _ a b)).symm (h.shift a b)
  exact Contractible.of_htpyEquiv ((HtpyEquiv.refl P).tensor ((HtpyEquiv.refl C).tensor
    (htpyEquiv_wordTensor_crossingCone_tensor w x V))).symm
    (Contractible.tensor_tensor_wordTensor_twist P C w _ (hshift 1 (-1)) (hshift (-1) 0))

/-- **Lifting through crossing changes**, with the obstructions computed. Let `u` be a list of
crossings, `C`, `W`, `T`, `P` complexes. Suppose that for every splitting `u = u₁ ++ x :: u₂`
the chain maps to `T` of the bidegrees `(a + 1, b)` and `(a - 1, b + 1)` from the complex
`C ⊗ (u₁⁺ u₂⁻ · W)` are null-homotopic, where `u₁⁺` is the positive word and `u₂⁻` the word of
inverse letters, and that `P` tensored with this complex is contractible. Then every chain map
`g : C ⊗ (u⁺ · W) → T` of bidegree `(a, b)` factors up to homotopy as `g' ∘ Φ` through a chain
map `Φ : C ⊗ (u⁺ · W) → C ⊗ (u⁻ · W)` for which `P ⊗ Φ` is a homotopy equivalence. -/
theorem exists_lift_crossingChange_of_words (P C T : BimoduleComplex k n) {a b : ℤ}
    (u : List (Fin (n - 1))) (W : BimoduleComplex k n)
    (H1 : ∀ u₁ x u₂, u = u₁ ++ x :: u₂ →
      NullHom (C.tensor (wordTensor (posWord u₁ ++ negWord u₂) W)) T (a + 1) b ∧
        NullHom (C.tensor (wordTensor (posWord u₁ ++ negWord u₂) W)) T (a - 1) (b + 1))
    (H2 : ∀ u₁ x u₂, u = u₁ ++ x :: u₂ →
      Contractible (P.tensor (C.tensor (wordTensor (posWord u₁ ++ negWord u₂) W))))
    (g : (C.tensor (wordTensor (posWord u) W)).carrier →ₗ[k] T.carrier)
    (hg : IsChainMap (C.tensor (wordTensor (posWord u) W)) T a b g) :
    ∃ (Φ : (C.tensor (wordTensor (posWord u) W)).carrier →ₗ[k]
        (C.tensor (wordTensor (negWord u) W)).carrier)
      (hΦ : IsChainMap (C.tensor (wordTensor (posWord u) W))
        (C.tensor (wordTensor (negWord u) W)) 0 0 Φ)
      (g' : (C.tensor (wordTensor (negWord u) W)).carrier →ₗ[k] T.carrier),
      IsChainMap (C.tensor (wordTensor (negWord u) W)) T a b g' ∧
      IsNullHtpy (C.tensor (wordTensor (posWord u) W)) T a b (g' ∘ₗ Φ - g) ∧
      IsHtpyEquivMap (P.tensor (C.tensor (wordTensor (posWord u) W)))
        (P.tensor (C.tensor (wordTensor (negWord u) W)))
        (tensorMap LinearMap.id Φ (fun _ _ => rfl) hΦ.xl) := by
  refine exists_lift_crossingChange P C T u W (fun u₁ x u₂ hu => ?_) (fun u₁ x u₂ hu => ?_) g hg
  · obtain ⟨h1, h2⟩ := H1 u₁ x u₂ hu
    rw [wordTensor_append] at h1 h2
    exact nullHom_tensor_wordTensor_crossingCone C _ x _
      (h1.congr_deg rfl (add_sub_cancel_right b 1).symm) h2
  · have h := H2 u₁ x u₂ hu
    rw [wordTensor_append] at h
    exact contractible_tensor_tensor_wordTensor_crossingCone P C _ x _ h

end Obstruction

end Soergel
