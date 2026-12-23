/-
Marked surfaces and maps of pieces.
-/
import Canon.Bordism.OpenClosed.Category
import Canon.Bordism.OpenClosed.DiffeomorphismClass
import Canon.Lemmas.OpenClosedTFT.Marked.DatumTransport
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces

/-!
# Marked surfaces and maps of pieces

A map of one-manifolds may carry pieces to pieces, parameters to parameters.  Relabelling an end
of a cobordism by such a diffeomorphism reindexes the datum of its marked surface.

## Main definitions and results

* `OpenClosedTFT.CurvePieces.Carries`: a map carries pieces to pieces.
* `OpenClosedTFT.MarkedSurface.HasDatum.relabelOut`,
  `OpenClosedTFT.MarkedSurface.HasDatum.relabelIn`: relabelled ends.
* `OpenClosedTFT.MarkedSurface.equiv_of_ofBordism`: marked surfaces see the whole ends.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

namespace CurvePieces

section Carries

variable {X X' X'' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [IsManifold (𝓡∂ 1) ∞ X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 1) X']
  [IsManifold (𝓡∂ 1) ∞ X'] [TopologicalSpace X''] [ChartedSpace (EuclideanHalfSpace 1) X'']
  [IsManifold (𝓡∂ 1) ∞ X''] {o : Manifold.Orientation (𝓡∂ 1) X}
  {o' : Manifold.Orientation (𝓡∂ 1) X'} {o'' : Manifold.Orientation (𝓡∂ 1) X''}
  {γ γ' γ'' α α' α'' : Type} {P : CurvePieces o γ α} {P' : CurvePieces o' γ' α'}
  {P'' : CurvePieces o'' γ'' α''}

/-- The map `φ` carries the pieces of `P` to those of `P'` through `σ` and `τ`. -/
structure Carries (P : CurvePieces o γ α) (P' : CurvePieces o' γ' α') (φ : X → X')
    (σ : γ ≃ γ') (τ : α ≃ α') : Prop where
  circle : ∀ c z, φ (P.circle c z) = P'.circle (σ c) z
  interval : ∀ a s, φ (P.interval a s) = P'.interval (τ a) s

/-- The identity carries pieces to themselves. -/
theorem Carries.refl (P : CurvePieces o γ α) :
    P.Carries P id (Equiv.refl γ) (Equiv.refl α) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Maps carrying pieces compose. -/
theorem Carries.trans {φ : X → X'} {ψ : X' → X''} {σ : γ ≃ γ'} {σ' : γ' ≃ γ''} {τ : α ≃ α'}
    {τ' : α' ≃ α''} (h : P.Carries P' φ σ τ) (h' : P'.Carries P'' ψ σ' τ') :
    P.Carries P'' (ψ ∘ φ) (σ.trans σ') (τ.trans τ') :=
  ⟨fun c z => (congrArg ψ (h.circle c z)).trans (h'.circle _ z),
    fun a s => (congrArg ψ (h.interval a s)).trans (h'.interval _ s)⟩

/-- A left inverse carries the pieces back. -/
theorem Carries.symm {φ : X → X'} {ψ : X' → X} {σ : γ ≃ γ'} {τ : α ≃ α'}
    (h : P.Carries P' φ σ τ) (hψ : LeftInverse ψ φ) : P'.Carries P ψ σ.symm τ.symm := by
  refine ⟨fun c z => ?_, fun a s => ?_⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    rw [← h.circle, hψ, σ.symm_apply_apply]
  · obtain ⟨a, rfl⟩ := τ.surjective a
    rw [← h.interval, hψ, τ.symm_apply_apply]

/-- A map which carries pieces carries the reversed pieces. -/
theorem Carries.reverse {φ : X → X'} {σ : γ ≃ γ'} {τ : α ≃ α'} (h : P.Carries P' φ σ τ) :
    P.reverse.Carries P'.reverse φ σ τ :=
  ⟨fun c z => h.circle c (circleFlip z), fun a s => h.interval a (BordismB.intervalFlip s)⟩

end Carries

end CurvePieces

namespace MarkedSurface

variable {γ γ' α α' : Type}

section Bordism

variable {X X' Y Y' : CompactOrientedCurve} {δ δ' β β' : Type} [Finite α] [Finite β]

/-- **Relabelling the outgoing end** by a diffeomorphism which carries pieces reindexes the
datum. -/
theorem HasDatum.relabelOut {W : OpenClosedBordism X Y} {P : CurvePieces X.orientation γ α}
    {Q : CurvePieces (-Y.orientation) δ β} {Q' : CurvePieces (-Y'.orientation) δ' β'}
    {d : SurfaceDatum.{0, 0, 0} (γ ⊕ δ) (α ⊕ β)} (h : (ofBordism W P Q).HasDatum d)
    {g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier} (hg : Y.orientation.Preserves Y'.orientation g)
    {σ : δ ≃ δ'} {τ : β ≃ β'} (hQ : Q.Carries Q' g σ τ) :
    (ofBordism (W.relabelOut g hg) P Q').HasDatum
      (d.relabel ((Equiv.refl γ).sumCongr σ) ((Equiv.refl α).sumCongr τ)) := by
  refine h.map (M' := ofBordism (W.relabelOut g hg) P Q') (Homeomorph.refl W.carrier) _ _
    (fun _ => Iff.rfl) (fun c => ?_) fun a s => ?_
  · refine (image_id _).trans (congrArg range (funext fun z => ?_))
    rcases c with c | c
    · exact (circleEnd_ofBordism_inl W P Q c z).trans
        (circleEnd_ofBordism_inl (W.relabelOut g hg) P Q' c z).symm
    · refine (circleEnd_ofBordism_inr W P Q c z).trans
        (Eq.trans ?_ (circleEnd_ofBordism_inr (W.relabelOut g hg) P Q' (σ c) z).symm)
      show W.outEnd (Q.circle c z) = W.outEnd (g.symm (Q'.circle (σ c) z))
      rw [← hQ.circle, g.symm_apply_apply]
  · rcases a with a | a
    · exact (intervalEnd_ofBordism_inl W P Q a s).trans
        (intervalEnd_ofBordism_inl (W.relabelOut g hg) P Q' a s).symm
    · refine (intervalEnd_ofBordism_inr W P Q a s).trans
        (Eq.trans ?_ (intervalEnd_ofBordism_inr (W.relabelOut g hg) P Q' (τ a) s).symm)
      show W.outEnd (Q.interval a s) = W.outEnd (g.symm (Q'.interval (τ a) s))
      rw [← hQ.interval, g.symm_apply_apply]

/-- **Relabelling the incoming end** by a diffeomorphism which carries pieces reindexes the
datum. -/
theorem HasDatum.relabelIn {W : OpenClosedBordism X Y} {P : CurvePieces X.orientation γ α}
    {P' : CurvePieces X'.orientation γ' α'} {Q : CurvePieces (-Y.orientation) δ β}
    {d : SurfaceDatum.{0, 0, 0} (γ ⊕ δ) (α ⊕ β)} (h : (ofBordism W P Q).HasDatum d)
    {f : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier} (hf : X'.orientation.Preserves X.orientation f)
    {σ : γ' ≃ γ} {τ : α' ≃ α} (hP : P'.Carries P f σ τ) :
    (ofBordism (W.relabelIn f hf) P' Q).HasDatum
      (d.relabel (σ.symm.sumCongr (Equiv.refl δ)) (τ.symm.sumCongr (Equiv.refl β))) := by
  refine h.map (M' := ofBordism (W.relabelIn f hf) P' Q) (Homeomorph.refl W.carrier) _ _
    (fun _ => Iff.rfl) (fun c => ?_) fun a s => ?_
  · refine (image_id _).trans (congrArg range (funext fun z => ?_))
    rcases c with c | c
    · refine (circleEnd_ofBordism_inl W P Q c z).trans
        (Eq.trans ?_ (circleEnd_ofBordism_inl (W.relabelIn f hf) P' Q (σ.symm c) z).symm)
      show W.inEnd (P.circle c z) = W.inEnd (f (P'.circle (σ.symm c) z))
      rw [hP.circle, σ.apply_symm_apply]
    · exact (circleEnd_ofBordism_inr W P Q c z).trans
        (circleEnd_ofBordism_inr (W.relabelIn f hf) P' Q c z).symm
  · rcases a with a | a
    · refine (intervalEnd_ofBordism_inl W P Q a s).trans
        (Eq.trans ?_ (intervalEnd_ofBordism_inl (W.relabelIn f hf) P' Q (τ.symm a) s).symm)
      show W.inEnd (P.interval a s) = W.inEnd (f (P'.interval (τ.symm a) s))
      rw [hP.interval, τ.apply_symm_apply]
    · exact (intervalEnd_ofBordism_inr W P Q a s).trans
        (intervalEnd_ofBordism_inr (W.relabelIn f hf) P' Q a s).symm

omit [Finite α] [Finite β] in
/-- A map which respects the marks of two cobordisms respects their ends. -/
theorem apply_ends_of_marks {W W' : OpenClosedBordism X Y} {P : CurvePieces X.orientation γ α}
    {Q : CurvePieces (-Y.orientation) δ β} {ψ : W.carrier → W'.carrier}
    (hc : ∀ c z, ψ ((ofBordism W P Q).circleEnd c z) = (ofBordism W' P Q).circleEnd c z)
    (hi : ∀ a s, ψ ((ofBordism W P Q).intervalEnd a s) = (ofBordism W' P Q).intervalEnd a s) :
    (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧ ∀ y, ψ (W.outEnd y) = W'.outEnd y := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · exact (congrArg ψ (circleEnd_ofBordism_inl W P Q c z).symm).trans
        ((hc (Sum.inl c) z).trans (circleEnd_ofBordism_inl W' P Q c z))
    · exact (congrArg ψ (intervalEnd_ofBordism_inl W P Q a s).symm).trans
        ((hi (Sum.inl a) s).trans (intervalEnd_ofBordism_inl W' P Q a s))
  · rcases Q.cover y with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · exact (congrArg ψ (circleEnd_ofBordism_inr W P Q c z).symm).trans
        ((hc (Sum.inr c) z).trans (circleEnd_ofBordism_inr W' P Q c z))
    · exact (congrArg ψ (intervalEnd_ofBordism_inr W P Q a s).symm).trans
        ((hi (Sum.inr a) s).trans (intervalEnd_ofBordism_inr W' P Q a s))

omit [Finite α] [Finite β] in
/-- An equivalence of the marked surfaces of two cobordisms is one of the cobordisms. -/
theorem equiv_of_ofBordism {W W' : OpenClosedBordism X Y} {P : CurvePieces X.orientation γ α}
    {Q : CurvePieces (-Y.orientation) δ β}
    (h : (ofBordism W P Q).Equiv (ofBordism W' P Q)) : W.Equiv W' :=
  let ⟨ψ, ho, hc, hi⟩ := h
  ⟨ψ, ho, apply_ends_of_marks hc hi⟩

end Bordism

end MarkedSurface

end OpenClosedTFT
