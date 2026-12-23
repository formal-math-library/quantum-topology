/-
Maps of graphs which are induced by homeomorphisms of the thickenings.
-/
import Canon.Lemmas.Surface.FatGraph.Moves

/-!
# Maps of graphs induced by homeomorphisms

* `Surface.FatGraph.WalkMap.IsInducedBy`: a map of graphs is, up to homotopy, the restriction of a
  homeomorphism of the thickenings.
* `Surface.FatGraph.WalkMap.IsInducedBy.congr`, `Surface.FatGraph.WalkMap.IsInducedBy.comp`:
  homotopic maps and composites.
* `Surface.FatGraph.FatMap.isRealised_iff`: realised fat maps are those whose blow-ups are induced.
* `Surface.FatGraph.homotopic_shift`: the homotopy by which representatives are shifted.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {X Y Z : FatGraph}

namespace WalkMap

/-- A map of graphs is determined by its values. -/
theorem ext' {w w' : WalkMap X Y} (hb : w.base = w'.base) (hw : w.word = w'.word) : w = w' := by
  cases w
  cases w'
  subst hb hw
  rfl

/-- A map of graphs has at most one map of spaces. -/
theorem IsSpaceMap.unique {w : WalkMap X Y} {F F' : C(X.Space, Y.Space)} (h : w.IsSpaceMap F)
    (h' : w.IsSpaceMap F') : F = F' := by
  refine ContinuousMap.ext fun z => ?_
  induction z using Quot.ind with
  | mk p => exact (h p.1 p.2).trans (h' p.1 p.2).symm

/-- The map of graphs is, up to homotopy, the restriction of the homeomorphism `Φ` of the
thickenings. -/
def IsInducedBy (w : WalkMap X Y) (Φ : X.Thickening ≃ₜ Y.Thickening) : Prop :=
  ∃ F, w.IsSpaceMap F ∧
    (Y.toThickening.comp F).Homotopic ((Φ : C(_, _)).comp X.toThickening)

variable {w : WalkMap X Y} {Φ : X.Thickening ≃ₜ Y.Thickening}

/-- The map of spaces of an induced map is homotopic to the homeomorphism on the graph. -/
theorem IsInducedBy.homotopic (h : w.IsInducedBy Φ) {F : C(X.Space, Y.Space)}
    (hF : w.IsSpaceMap F) :
    (Y.toThickening.comp F).Homotopic ((Φ : C(_, _)).comp X.toThickening) := by
  obtain ⟨F', hF', hh⟩ := h
  rwa [hF.unique hF']

/-- A map with a homotopic map of spaces is induced by the same homeomorphism. -/
theorem IsInducedBy.congr (h : w.IsInducedBy Φ) {w' : WalkMap X Y} {F F' : C(X.Space, Y.Space)}
    (hF : w.IsSpaceMap F) (hF' : w'.IsSpaceMap F') (hh : F'.Homotopic F) : w'.IsInducedBy Φ :=
  ⟨F', hF', (ContinuousMap.Homotopic.comp (.refl _) hh).trans (h.homotopic hF)⟩

/-- A map whose map of spaces is homotopic to a composite of induced ones is induced by the
composite homeomorphism. -/
theorem IsInducedBy.comp {w' : WalkMap Y Z} {u : WalkMap X Z}
    {Ψ : Y.Thickening ≃ₜ Z.Thickening} (h : w.IsInducedBy Φ) (h' : w'.IsInducedBy Ψ)
    {F : C(X.Space, Y.Space)} {F' : C(Y.Space, Z.Space)} {K : C(X.Space, Z.Space)}
    (hF : w.IsSpaceMap F) (hF' : w'.IsSpaceMap F') (hK : u.IsSpaceMap K)
    (hh : K.Homotopic (F'.comp F)) : u.IsInducedBy (Φ.trans Ψ) := by
  refine ⟨K, hK, (ContinuousMap.Homotopic.comp (.refl _) hh).trans ?_⟩
  exact (ContinuousMap.Homotopic.comp (h'.homotopic hF') (.refl F)).trans
    (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (Ψ : C(Y.Thickening, Z.Thickening)))
      (h.homotopic hF))

/-- A map which is the identity up to homotopy is induced by the identity. -/
theorem isInducedBy_refl {u : WalkMap X X} {K : C(X.Space, X.Space)} (hK : u.IsSpaceMap K)
    (hh : K.Homotopic (ContinuousMap.id _)) : u.IsInducedBy (Homeomorph.refl _) :=
  ⟨K, hK, ContinuousMap.Homotopic.comp (.refl X.toThickening) hh⟩

end WalkMap

/-- Realised fat maps are those whose blow-ups are induced by homeomorphisms. -/
theorem FatMap.isRealised_iff (p : FatMap X Y) : p.IsRealised ↔
    ∃ (Φ : X.blowUp.Thickening ≃ₜ Y.blowUp.Thickening) (pb : WalkMap X.blowUp Y.blowUp),
      pb.word = p.blowUpWord ∧ pb.base = p.blowUpBase ∧ pb.IsInducedBy Φ := by
  refine ⟨fun ⟨Φ, pb, F, hw, hb, hF, hh⟩ => ⟨Φ, pb, hw, hb, F, hF, hh⟩, ?_⟩
  rintro ⟨Φ, pb, hw, hb, F, hF, hh⟩
  exact ⟨Φ, pb, F, hw, hb, hF, hh⟩

/-- If `Φ` restricts to `P` on the graphs and `H` followed after `P` is conjugate to `φ` by `θ`,
then `P` followed after `H` is conjugate to `φ` by `θ` transported along `Φ`. -/
theorem homotopic_shift {A A' B B' S : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace S] {i : C(A, B)}
    {i' : C(A', B')} {r : C(B, A)} {r' : C(B', A')}
    (hr : (i.comp r).Homotopic (ContinuousMap.id _))
    (hr' : (r'.comp i').Homotopic (ContinuousMap.id _)) (Φ : B ≃ₜ B') {θ : C(B, S)} {φ : C(S, S)}
    {P : C(A, A')} {H : C(A', A)} {M : C(A', A')}
    (hP : (i'.comp P).Homotopic ((Φ : C(_, _)).comp i))
    (hH : ((θ.comp i).comp (H.comp P)).Homotopic ((φ.comp θ).comp i))
    (hM : M.Homotopic (P.comp H)) :
    (((θ.comp (Φ.symm : C(B', B))).comp i').comp M).Homotopic
      ((φ.comp (θ.comp (Φ.symm : C(B', B)))).comp i') := by
  open ContinuousMap in
  set Ψ : C(B', B) := (Φ.symm : C(B', B))
  have hΨ : Ψ.comp (Φ : C(_, _)) = ContinuousMap.id B :=
    ContinuousMap.ext fun b => Φ.symm_apply_apply b
  have hΦ : (Φ : C(B, B')).comp Ψ = ContinuousMap.id B' :=
    ContinuousMap.ext fun b => Φ.apply_symm_apply b
  set Q : C(A', A) := r.comp (Ψ.comp i')
  -- `Q` is inverse to `P` up to homotopy
  have hiQ : (i.comp Q).Homotopic (Ψ.comp i') := Homotopic.comp hr (.refl (Ψ.comp i'))
  have hPQ : (P.comp Q).Homotopic (ContinuousMap.id A') := by
    have h1 : ((i'.comp P).comp Q).Homotopic (((Φ : C(_, _)).comp i).comp Q) :=
      Homotopic.comp hP (.refl Q)
    have h2 : (((Φ : C(_, _)).comp i).comp Q).Homotopic i' := by
      have h : (((Φ : C(B, B')).comp i).comp Q).Homotopic (((Φ : C(B, B')).comp Ψ).comp i') :=
        Homotopic.comp (.refl (Φ : C(B, B'))) hiQ
      rwa [hΦ, id_comp] at h
    have h3 : (r'.comp ((i'.comp P).comp Q)).Homotopic (r'.comp i') :=
      Homotopic.comp (.refl r') (h1.trans h2)
    exact ((Homotopic.comp hr'.symm (.refl (P.comp Q))).trans h3).trans hr'
  have hleft : (((θ.comp Ψ).comp i').comp M).Homotopic ((θ.comp i).comp H) := by
    have h1 : (((θ.comp Ψ).comp i').comp M).Homotopic ((θ.comp Ψ).comp ((i'.comp P).comp H)) :=
      Homotopic.comp (.refl ((θ.comp Ψ).comp i')) hM
    have h2 : ((θ.comp Ψ).comp ((i'.comp P).comp H)).Homotopic
        ((θ.comp Ψ).comp (((Φ : C(_, _)).comp i).comp H)) :=
      Homotopic.comp (.refl _) (Homotopic.comp hP (.refl H))
    refine h1.trans (h2.trans ?_)
    rw [comp_assoc θ, ← comp_assoc Ψ, ← comp_assoc Ψ, hΨ, id_comp, ← comp_assoc θ]
  have hright : ((φ.comp (θ.comp Ψ)).comp i').Homotopic ((θ.comp i).comp H) := by
    have h1 : ((φ.comp (θ.comp Ψ)).comp i').Homotopic (((φ.comp θ).comp i).comp Q) :=
      Homotopic.comp (.refl (φ.comp θ)) hiQ.symm
    have h2 : (((θ.comp i).comp H).comp (P.comp Q)).Homotopic ((θ.comp i).comp H) :=
      Homotopic.comp (.refl ((θ.comp i).comp H)) hPQ
    exact (h1.trans (Homotopic.comp hH.symm (.refl Q))).trans h2
  exact hleft.trans hright.symm

end FatGraph

end Surface

end
