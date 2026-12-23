import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsHcomp
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsZigzag
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass

/-!
# Units and counits with invertible zigzags

Over a 4-simplex of a pinned bisimplicial space with sides `r', l, r, l'` a unit, a counit on the
first copies of the sides and another one on the second copies, each with an invertible zigzag,
are enough for an adjunction with the given unit and the given first counit.

## Main results

* `HigherCat.HoPoint.exists_isIso_edgeClass`: points of one component are isomorphic by an arrow
  that keeps the edges of the arrows composed with it.
* `HigherCat.Bridge.IsPinned.exists_isTriangleData_of_isIso_zigzags`
* `HigherCat.Bridge.IsPinned.isIso_hcomp_comp_hcomp`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open HoPoint

/-- Points in one component are isomorphic by an arrow that keeps the components of the edges of
the arrows composed with it. -/
theorem HoPoint.exists_isIso_edgeClass {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q : HoPoint hZ} (h : SSet.π₀.mk p.point = SSet.π₀.mk q.point) :
    ∃ v : p ⟶ q, IsIso v ∧
      (∀ {r : HoPoint hZ} (f : q ⟶ r), (arrow (v ≫ f)).edgeClass = (arrow f).edgeClass) ∧
        ∀ {r : HoPoint hZ} (f : r ⟶ p), (arrow (f ≫ v)).edgeClass = (arrow f).edgeClass := by
  have := hZ.1 0
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have h₀ := intervalVertex_zero_comp_edge γ
  have h₁ := intervalVertex_one_comp_edge γ
  obtain ⟨v, hv, hp⟩ := exists_isPath (hZ := hZ) (pathArrow _) (p := p) (q := q)
    ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _))
    ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))
  exact ⟨v, hp.isIso, fun f => BraidedDualizability.FFT.edgeClass_pathArrow_comp f _ h₀ h₁ v hv,
    fun f => BraidedDualizability.FFT.edgeClass_comp_pathArrow f _ h₀ h₁ v hv⟩

namespace Bridge.IsPinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)

/-- A unit, a counit on the first copies and a counit on the second copies of the sides, each with
an invertible zigzag, give the triangle identities for the unit and the first counit when the first
sides are isomorphic to their copies. -/
theorem exists_isTriangleData_of_isIso_zigzags {ω : levelPoint W 4}
    (η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3))
    (ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2))
    (ε' : hW.Cell (edgeOf W ω 2 4) (edgeOf W ω 2 2))
    (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω))
    (hb : Nonempty ((⟨edgeOf W ω 0 1⟩ : HoPoint (hW.segal 1)) ≅ ⟨edgeOf W ω 2 3⟩))
    (hr : IsIso (hW.rightZigzag η ε))
    (hl : IsIso (hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3) (k' := 4)
          (by decide) (by decide) (by decide) (by decide) (hW.degenerateCell 3 1 κ ≫ η) (𝟙 _) ≫
        hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) (𝟙 _) ε')) :
    ∃ (a : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4))
      (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) (_ : IsIso a) (_ : IsIso b),
      hW.IsTriangleData a b η ε := by
  obtain ⟨B⟩ := hb
  let b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3) := B.hom
  have hb : IsIso b := B.isIso_hom
  obtain ⟨a, ha, hl⟩ := hl
  have : IsIso a := ⟨_, hl, ha⟩
  -- the left triangle identity, for every counit with copy `ε'`
  have key : ∀ (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso b] ε₁,
      hW.copyCounit a b ε₁ = ε' → a ≫ hW.leftZigzag a b η ε₁ = 𝟙 _ := fun b _ ε₁ h =>
    (congrArg (a ≫ ·) (hW.leftZigzag_eq_hcomp a b η ε₁ κ h)).trans hl
  have copy : ∀ (b : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)) [IsIso b],
      hW.copyCounit a b (hW.hcomp (by decide) (by decide) (by decide) (by decide) b a ≫ ε') =
        ε' := fun b _ => by
    rw [copyCounit, ← Category.assoc, hW.hcomp_comp, IsIso.inv_hom_id, IsIso.inv_hom_id,
      hW.hcomp_id, Category.id_comp]
  have h := hW.hcomp_rightZigzag_comp a b η _ (key b _ (copy b)) ε
  rw [← Category.assoc, hW.hcomp_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    Category.id_comp] at h
  exact ⟨a, hW.rightZigzag η ε, ‹_›, hr,
    key _ _ ((congrArg (hW.copyCounit a (hW.rightZigzag η ε)) h.symm).trans (copy _)), rfl⟩

variable {N : ℕ} {ω : levelPoint W N}

/-- **Two halves of a zigzag.** A cell into a triangle of a simplex and one out of a triangle with
the same long side, between invertible cells on their short sides, have horizontal composites that
compose to an invertible cell when their long sides do. -/
theorem isIso_hcomp_comp_hcomp {i j k i' j' k' l p q r : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (hij' : i' ≤ j') (hjk' : j' ≤ k') (hil : i' ≤ l) (hlk : l ≤ k') (hpq : p ≤ q) (hqr : q ≤ r)
    {P P' : levelPoint W 2} {x y z x' y' z' : levelPoint W 1}
    (hP₂ : levelMap (SimplexCategory.δ (2 : Fin 3)) P = x)
    (hP₀ : levelMap (SimplexCategory.δ (0 : Fin 3)) P = y)
    (hP₁ : levelMap (SimplexCategory.δ (1 : Fin 3)) P = z)
    (hP₂' : levelMap (SimplexCategory.δ (2 : Fin 3)) P' = x')
    (hP₀' : levelMap (SimplexCategory.δ (0 : Fin 3)) P' = y')
    (hP₁' : levelMap (SimplexCategory.δ (1 : Fin 3)) P' = z')
    (w : hW.Cell P (triangleOf W ω i' j' k')) (w' : hW.Cell (triangleOf W ω i' l k') P')
    (h : IsIso (hW.face _ hP₁ (levelMap_δ_one ω hij' hjk') w ≫
      hW.face _ (levelMap_δ_one ω hil hlk) hP₁' w'))
    (a : hW.Cell (edgeOf W ω i j) x) (b : hW.Cell (edgeOf W ω j k) y)
    (a' : hW.Cell x' (edgeOf W ω p q)) (b' : hW.Cell y' (edgeOf W ω q r))
    [IsIso a] [IsIso b] [IsIso a'] [IsIso b'] :
    IsIso (hW.hcomp hij hjk hij' hjk' (a ≫ hW.face _ hP₂ (levelMap_δ_two ω i' j' k') w)
        (b ≫ hW.face _ hP₀ (levelMap_δ_zero ω hij' hjk') w) ≫
      hW.hcomp hil hlk hpq hqr (hW.face _ (levelMap_δ_two ω i' l k') hP₂' w' ≫ a')
        (hW.face _ (levelMap_δ_zero ω hil hlk) hP₀' w' ≫ b')) := by
  obtain ⟨γ, hγ, e⟩ := hW.exists_hcomp_eq_comp_face hij hjk hij' hjk' hP₂ hP₀ hP₁ w a b
  obtain ⟨γ', hγ', e'⟩ := hW.exists_hcomp_eq_face_comp hil hlk hpq hqr hP₂' hP₀' hP₁' w' a' b'
  rw [e, e', Category.assoc, ← Category.assoc _ _ γ']
  infer_instance

end Bridge.IsPinned

end HigherCat
