/-
Labelled combinatorial 3-manifolds with the same interior 2-cells.
-/
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.TuraevViro.CylinderCells.Value

/-!
# Labelled manifolds with the same interior 2-cells

Two labelled combinatorial 3-manifolds whose interior 2-cells correspond have the same pairings,
when the graphs on the boundary spheres of their 3-cells have the same values for the same colours
of the interior 2-cells.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_eq_of_interior`: the
  pairings are equal.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {M : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
  {X : M.toCellGluing.MEdge → C}

omit [PivotalCategoryB C] in
/-- Colours of the free 2-cells and of the two sides of every interior one are colours of all
2-cells. -/
theorem exists_colours (S : M.SideChoice b) {J : S.chosen → Type*}
    (x : ∀ s : S.chosen, J s → M.outerColours o b X s.1)
    (y : ∀ s : S.chosen, J s → M.outerColours o b X (M.partner b s.1))
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    ∃ χ : (∀ s, J s) → ∀ i, M.outerColours o b X i, (∀ a (t : M.BoundaryFace), χ a t.1 = ψ t) ∧
      (∀ a (s : S.chosen), χ a s.1 = x s (a s)) ∧
      ∀ a (s : S.chosen), χ a (M.partner b s.1) = y s (a s) := by
  have h : ∀ (a : ∀ s, J s) i, ∃ c : M.outerColours o b X i,
      (∀ t : M.BoundaryFace, t.1 = i → HEq c (ψ t)) ∧
      (∀ s : S.chosen, s.1 = i → HEq c (x s (a s))) ∧
      ∀ s : S.chosen, M.partner b s.1 = i → HEq c (y s (a s)) := by
    intro a i
    by_cases hi : M.partner b i = i
    · refine ⟨ψ ⟨i, (M.partner_eq_self_iff b i).1 hi⟩, ?_, ?_, ?_⟩
      · rintro t rfl
        rfl
      · rintro s rfl
        exact absurd hi (S.partner_ne _ s.2)
      · rintro s rfl
        rw [M.involutive_partner b] at hi
        exact absurd hi.symm (S.partner_ne _ s.2)
    · by_cases hS : i ∈ S.chosen
      · refine ⟨x ⟨i, hS⟩ (a ⟨i, hS⟩), ?_, ?_, ?_⟩
        · rintro t rfl
          exact absurd ((M.partner_eq_self_iff b _).2 t.2) hi
        · rintro s rfl
          rfl
        · rintro s rfl
          exact absurd hS ((S.mem_iff _ (S.partner_ne _ s.2)).1 s.2)
      · have hS' : M.partner b i ∈ S.chosen := not_not.1 (mt (S.mem_iff i hi).2 hS)
        obtain ⟨j, rfl⟩ : ∃ j, M.partner b j = i := ⟨_, M.involutive_partner b i⟩
        rw [M.involutive_partner b] at hS'
        refine ⟨y ⟨j, hS'⟩ (a ⟨j, hS'⟩), ?_, ?_, ?_⟩
        · intro t ht
          exact absurd ((M.partner_eq_self_iff b _).2 (ht ▸ t.2)) hi
        · intro s hs
          exact absurd (hs ▸ s.2) hS
        · intro s hs
          obtain rfl : s = ⟨j, hS'⟩ := Subtype.ext ((M.involutive_partner b).injective hs)
          rfl
  choose χ h₁ h₂ h₃ using h
  exact ⟨χ, fun a t => eq_of_heq (h₁ a _ t rfl), fun a s => eq_of_heq (h₂ a _ s rfl),
    fun a s => eq_of_heq (h₃ a _ s rfl)⟩

end Colours

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {M M' : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
  {o' : M'.EdgeOrientation} {b' : M'.FirstSides} {X : M.toCellGluing.MEdge → C}
  {X' : M'.toCellGluing.MEdge → C}

/-- **Labelled manifolds with the same interior 2-cells have the same pairings**, when the values of
the graphs on the boundary spheres agree for the same colours of the interior 2-cells. -/
theorem dualDistrib_labelledInvariant_eq_of_interior [Fintype M.Cell] [Fintype M'.Cell]
    (π : (Σ p, M'.Face p) → Σ p, M.Face p) (hπ : ∀ i, π (M'.partner b' i) = M.partner b (π i))
    (hfree : ∀ i, M.partner b (π i) = π i → M'.partner b' i = i)
    (hinj : ∀ i j, M'.partner b' i ≠ i → π i = π j → i = j) (hsurj : Function.Surjective π)
    (hlet : ∀ i, M'.partner b' i ≠ i →
      faceLetters (M'.sphere i.1) (o'.onCell i.1) (M'.cellLabel X' i.1) (b'.1 i.1).1 i.2 =
        faceLetters (M.sphere (π i).1) (o.onCell _) (M.cellLabel X _) (b.1 _).1 (π i).2)
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hev : ∀ (χ : ∀ i, M.outerColours o b X i) (χ' : ∀ i, M'.outerColours o' b' X' i),
      (∀ t : M.BoundaryFace, χ t.1 = ψ t) → (∀ t : M'.BoundaryFace, χ' t.1 = ψ' t) →
      (∀ i, M'.partner b' i ≠ i → HEq (χ' i) (χ (π i))) →
      ∏ p, graphEvaluation k (M'.sphere p).mirror (M'.hasGenus_sphere p).mirror
          (mirrorOrientation (M'.sphere p) (o'.onCell p)) (mirrorBase (M'.sphere p) (b'.1 p))
          (M'.cellLabel X' p) (fun f => χ' ⟨p, f⟩) =
        ∏ p, graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
          (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
          (M.cellLabel X p) fun f => χ ⟨p, f⟩) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  classical
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  obtain ⟨S⟩ := M.nonempty_sideChoice b
  let S' : M'.SideChoice b' := ⟨π ⁻¹' S.chosen, fun i hi h => S.partner_ne _ hi (by rw [← hπ, h]),
    fun i hi => by
      change π i ∈ S.chosen ↔ π (M'.partner b' i) ∉ S.chosen
      rw [hπ]
      exact S.mem_iff _ (mt (hfree i) hi)⟩
  let e : S'.chosen ≃ S.chosen := Equiv.ofBijective (fun s => ⟨π s.1, s.2⟩)
    ⟨fun s t h => Subtype.ext (hinj _ _ (S'.partner_ne _ s.2) (congrArg Subtype.val h)), fun s => by
      obtain ⟨i, hi⟩ := hsurj s.1
      exact ⟨⟨i, (congrArg (· ∈ S.chosen) hi).mpr s.2⟩, Subtype.ext hi⟩⟩
  have := Fintype.ofFinite S.chosen
  have := Fintype.ofFinite S'.chosen
  choose n x y hxy using fun s : S.chosen => M.exists_copairing o b X k (S.partner_ne s.1 s.2)
  have hlet₂ : ∀ i j, M'.partner b' i ≠ i → π i = j →
      faceLetters (M'.sphere i.1) (o'.onCell i.1) (M'.cellLabel X' i.1) (b'.1 i.1).1 i.2 =
        faceLetters (M.sphere j.1) (o.onCell _) (M.cellLabel X _) (b.1 _).1 j.2 := by
    rintro i _ hi rfl
    exact hlet i hi
  have hw : ∀ i j, M'.partner b' i ≠ i → π i = j →
      boundaryWord (M.sphere j.1).mirror (mirrorOrientation (M.sphere j.1) (o.onCell j.1))
          (mirrorBase (M.sphere j.1) (b.1 j.1)).1 (M.cellLabel X j.1) j.2 =
        boundaryWord (M'.sphere i.1).mirror (mirrorOrientation (M'.sphere i.1) (o'.onCell i.1))
          (mirrorBase (M'.sphere i.1) (b'.1 i.1)).1 (M'.cellLabel X' i.1) i.2 := fun i j hi h => by
    rw [boundaryWord_mirror_eq_letters, boundaryWord_mirror_eq_letters, hlet₂ i j hi h]
  have hp : ∀ s : S'.chosen, M'.partner b' (M'.partner b' s.1) ≠ M'.partner b' s.1 := fun s => by
    rw [M'.involutive_partner b']
    exact (S'.partner_ne _ s.2).symm
  let x' (s : S'.chosen) (a : Fin (n (e s))) : M'.outerColours o' b' X' s.1 :=
    x (e s) a ≫ eqToHom (hw s.1 (e s).1 (S'.partner_ne _ s.2) rfl)
  let y' (s : S'.chosen) (a : Fin (n (e s))) : M'.outerColours o' b' X' (M'.partner b' s.1) :=
    y (e s) a ≫ eqToHom (hw _ _ (hp s) (hπ s.1))
  have hxy' : ∀ (s : S'.chosen) u v, M'.sidePairing o' b' X' k s.1 (S'.partner_ne s.1 s.2) u v =
      ∑ a, M'.coFaceColours k o' b' X' s.1.1 s.1.2 (x' s a) u *
        M'.coFaceColours k o' b' X' _ _ (y' s a) v := by
    intro s u v
    have hs := hlet₂ s.1 (e s).1 (S'.partner_ne _ s.2) rfl
    have hs' := hlet₂ _ _ (hp s) (hπ s.1)
    let u₀ : M.faceColours o b X (e s).1 := u ≫ eqToHom (by
      rw [boundaryWord_eq_letters, boundaryWord_eq_letters, hs])
    let v₀ : M.faceColours o b X (M.partner b (e s).1) := v ≫ eqToHom (by
      rw [boundaryWord_eq_letters, boundaryWord_eq_letters, hs']; rfl)
    refine Eq.trans ?_ ((hxy (e s) u₀ v₀).trans (Finset.sum_congr rfl fun a _ =>
      congrArg₂ _ ?_ ?_))
    · exact faceDuality_congr k hs ((key _ _).trans ((key _ _).trans (key _ _)).symm) (key _ _).symm
    · exact (faceDuality_congr k hs (key _ _) (key _ _).symm).symm
    · exact (faceDuality_congr k hs' (key _ _) (key _ _).symm).symm
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_colours S x y ψ
  obtain ⟨χ', h₁', h₂', h₃'⟩ := exists_colours S' x' y' ψ'
  rw [M'.dualDistrib_labelledInvariant k o' b' X' S' x' y' hxy' ψ' χ' h₁' h₂' h₃',
    M.dualDistrib_labelledInvariant k o b X S x y hxy ψ χ h₁ h₂ h₃]
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun s => Fin (n s)) e) _ _ fun a => ?_
  have hΦ (s : S'.chosen) : Equiv.piCongrLeft (fun s => Fin (n s)) e a (e s) = a s :=
    Equiv.piCongrLeft_apply_apply (fun s => Fin (n s)) e a s
  refine hev _ _ (h₁ _) (h₁' _) fun i hi => ?_
  by_cases hS : i ∈ S'.chosen
  · rw [h₂' a ⟨i, hS⟩]
    refine (key _ _).trans (heq_of_eq ?_)
    rw [← hΦ]
    exact (h₂ _ (e ⟨i, hS⟩)).symm
  · obtain ⟨j, rfl⟩ : ∃ j, M'.partner b' j = i := ⟨_, M'.involutive_partner b' i⟩
    have hj : j ∈ S'.chosen := by
      have h := not_not.1 (mt (S'.mem_iff _ hi).2 hS)
      rwa [M'.involutive_partner b'] at h
    rw [h₃' a ⟨j, hj⟩]
    refine (key _ _).trans ?_
    rw [← hΦ, ← h₃ _ (e ⟨j, hj⟩), hπ]
    rfl

end TuraevViro.CombinatorialThreeManifold
