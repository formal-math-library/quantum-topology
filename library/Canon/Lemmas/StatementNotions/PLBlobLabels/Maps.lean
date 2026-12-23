import Canon.Lemmas.StatementNotions.PLBlobLabels.Glue

/-!
# Gluing and uniting labelled diagrams

Gluing the fields of labelled diagrams, and uniting diagrams on two manifolds, are linear in the
labels and compatible with forgetting blobs.

## Main definitions

* `PLBlob.LocalRelations.IsPush h f`: the linear map `f` glues diagrams.
* `PLBlob.LocalRelations.IsUnion i j f`: the bilinear map `f` unites diagrams.

## Main results

* `PLBlob.LocalRelations.exists_isPush`, `PLBlob.LocalRelations.exists_isUnion`: existence.
* `PLBlob.LocalRelations.IsPush.forget`, `PLBlob.LocalRelations.IsUnion.forget_left`,
  `PLBlob.LocalRelations.IsUnion.forget_right`: forgetting blobs.
-/

open Function PLTopology

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}

section Push

variable {X W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field W.boundary)}
  {h : GluingSequence X W} {P Q : Finset (Blob X)} {R R' : Finset (Blob W)}

variable (h) in
/-- The linear map `f` glues the fields of diagrams and keeps the blobs and their labels. -/
def IsPush (f : U.Labels C Q →ₗ[K] U.Labels C' R) : Prop :=
  ∀ x v w, U.IsDiagram C Q x v → S.Splits h w x →
    f (U.diagram C Q x v) = U.diagram C' R w (S.pushLabels h.proj v)

variable (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C')
include hC

variable (U) in
theorem exists_isExtension (hne : ∃ x, S.bd x ∈ C) :
    ∃ F : S.Field X → S.Field W, (∀ x, S.bd x ∈ C → S.Splits h (F x) x) ∧
      U.IsExtension h.isPart_proj C C' ∅ 0 F := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  choose F hF using hC
  have h' (x) (hx : S.bd x ∈ C) : S.Splits h (if hx : S.bd x ∈ C then F x hx else F x₀ hx₀) x ∧
      S.bd (if hx : S.bd x ∈ C then F x hx else F x₀ hx₀) ∈ C' := by
    rw [dif_pos hx]
    exact hF x hx
  exact ⟨fun x => if hx : S.bd x ∈ C then F x hx else F x₀ hx₀, fun x hx => (h' x hx).1,
    isExtension_glue h'⟩

variable (hR : ∀ b, b ∈ R ↔ ∃ a ∈ Q, a.push h.isPart_proj = b)
include hR

theorem isDiagram_push {x v w} (hx : U.IsDiagram C Q x v) (hw : S.Splits h w x) :
    U.IsDiagram C' R w (S.pushLabels h.proj v) := by
  obtain ⟨F, hF, hE⟩ := exists_isExtension U hC ⟨x, hx.1.2⟩
  have := hE.isDiagram (R := R) (by simpa using hR) hx
  rw [(hF x hx.1.2).eq hw] at this
  simpa using this

theorem exists_isPush : ∃ f : U.Labels C Q →ₗ[K] U.Labels C' R, IsPush h f := by
  by_cases hne : ∃ x, S.bd x ∈ C
  · obtain ⟨F, hF, hE⟩ := exists_isExtension U hC hne
    obtain ⟨g, hg⟩ := (hE.isMultilinear (Q := Q) (R := R) (by simpa using hR)).exists_lift
    refine ⟨g, fun x v w hx hw => (hg x v hx).trans ?_⟩
    rw [(hF x hx.1.2).eq hw]
    exact congrArg _ (funext fun c => add_zero _)
  · exact ⟨0, fun x v w hx => absurd ⟨x, hx.1.2⟩ hne⟩

/-- Gluing commutes with forgetting a blob. -/
theorem IsPush.forget (hR' : ∀ b, b ∈ R' ↔ ∃ a ∈ P, a.push h.isPart_proj = b) {a : Blob X}
    (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P) {f : U.Labels C Q →ₗ[K] U.Labels C' R}
    {g : U.Labels C P →ₗ[K] U.Labels C' R'} (hf : IsPush h f) (hg : IsPush h g)
    {r : U.Labels C Q →ₗ[K] U.Labels C P} {r' : U.Labels C' R →ₗ[K] U.Labels C' R'}
    (hr : IsForget a r) (hr' : IsForget (a.push h.isPart_proj) r') : g ∘ₗ r = r' ∘ₗ f := by
  refine labels_hom_ext fun x v hx => ?_
  obtain ⟨F, hF, hE⟩ := exists_isExtension U hC ⟨x, hx.1.2⟩
  have h0 {v} : S.pushLabels h.proj v =
      fun c => S.pushLabels h.proj v c + (0 : S.Field c.ball →₀ K) :=
    funext fun c => (add_zero _).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf x v _ hx (hF x hx.1.2), h0]
  exact hE.forget (by simpa using hR) hx hr hr' hQ (by simpa using hR') fun x v hx =>
    h0 ▸ hg x v _ hx (hF x hx.1.2)

end Push

section Union

variable {X Y Z : Manifold (n + 1)} {i : X → Z} {j : Y → Z} {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field Y.boundary)} {C'' : Set (S.Field Z.boundary)} {P Q : Finset (Blob X)}
  {P' Q' : Finset (Blob Y)} {R R' : Finset (Blob Z)}

variable (i j) in
/-- The bilinear map `f` unites the fields, the blobs and the labels of diagrams on `X` and `Y`. -/
def IsUnion (f : U.Labels C Q →ₗ[K] U.Labels C' Q' →ₗ[K] U.Labels C'' R) : Prop :=
  ∀ x v y u z, U.IsDiagram C Q x v → U.IsDiagram C' Q' y u → S.Restricts i z x →
    S.Restricts j z y → f (U.diagram C Q x v) (U.diagram C' Q' y u) =
      U.diagram C'' R z fun c => S.pushLabels i v c + S.pushLabels j u c

variable (h : Manifold.IsSum i j) (hC : ∀ x y z, S.Restricts i z x → S.Restricts j z y →
    S.bd x ∈ C → S.bd y ∈ C' → S.bd z ∈ C'')
  (hR : ∀ b, b ∈ R ↔ (∃ a ∈ Q, a.push h.isPart = b) ∨ ∃ a ∈ Q', a.push (IsSum.symm h).isPart = b)
include hC hR

theorem isDiagram_union {x v y u z} (hx : U.IsDiagram C Q x v) (hy : U.IsDiagram C' Q' y u)
    (hxz : S.Restricts i z x) (hyz : S.Restricts j z y) :
    U.IsDiagram C'' R z fun c => S.pushLabels i v c + S.pushLabels j u c := by
  have hF (x) := S.restricts_sumEquiv_symm h (x, y)
  rw [S.eq_of_restricts_summands h hxz hyz (hF x).1 (hF x).2]
  exact (isExtension_sum h hC hy hF).isDiagram (by simpa [Blob.pushEmb] using hR) hx

theorem exists_isUnion :
    ∃ f : U.Labels C Q →ₗ[K] U.Labels C' Q' →ₗ[K] U.Labels C'' R, IsUnion i j f := by
  have hF (x y) := S.restricts_sumEquiv_symm h (x, y)
  have h₁ (y u) (hy : U.IsDiagram C' Q' y u) : U.IsMultilinear C Q fun x v =>
      U.diagram C'' R ((S.sumEquiv h).symm (x, y)) fun c =>
        S.pushLabels i v c + S.pushLabels j u c :=
    (isExtension_sum h hC hy fun x => hF x y).isMultilinear (by simpa [Blob.pushEmb] using hR)
  have h₂ (x v) (hx : U.IsDiagram C Q x v) : U.IsMultilinear C' Q' fun y u =>
      U.diagram C'' R ((S.sumEquiv h).symm (x, y)) fun c =>
        S.pushLabels i v c + S.pushLabels j u c := by
    simp only [add_comm (S.pushLabels i v _)]
    exact (isExtension_sum (IsSum.symm h) (fun y x z hy hx hy' hx' => hC x y z hx hy hx' hy') hx
      fun y => (hF x y).symm).isMultilinear (by simpa [Blob.pushEmb, or_comm] using hR)
  obtain ⟨g, hg⟩ := exists_lift₂ h₁ h₂
  refine ⟨g, fun x v y u z hx hy hxz hyz => (hg x v y u hx hy).trans ?_⟩
  rw [S.eq_of_restricts_summands h (hF x y).1 (hF x y).2 hxz hyz]

/-- Uniting diagrams commutes with forgetting a blob of the first one. -/
theorem IsUnion.forget_left (hR' : ∀ b, b ∈ R' ↔ (∃ a ∈ P, a.push h.isPart = b) ∨
      ∃ a ∈ Q', a.push (IsSum.symm h).isPart = b) {a : Blob X} (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)
    {f : U.Labels C Q →ₗ[K] U.Labels C' Q' →ₗ[K] U.Labels C'' R}
    {g : U.Labels C P →ₗ[K] U.Labels C' Q' →ₗ[K] U.Labels C'' R'} (hf : IsUnion i j f)
    (hg : IsUnion i j g) {r : U.Labels C Q →ₗ[K] U.Labels C P}
    {r' : U.Labels C'' R →ₗ[K] U.Labels C'' R'} (hr : IsForget a r)
    (hr' : IsForget (a.push h.isPart) r') : g ∘ₗ r = f.compr₂ r' := by
  refine labels_hom_ext fun x v hx => labels_hom_ext fun y u hy => ?_
  have hF (x) := S.restricts_sumEquiv_symm h (x, y)
  rw [LinearMap.compr₂_apply, hf x v y u _ hx hy (hF x).1 (hF x).2]
  exact (isExtension_sum h hC hy hF).forget (by simpa [Blob.pushEmb] using hR) hx hr hr' hQ
    (by simpa [Blob.pushEmb] using hR') (g := g.flip (U.diagram C' Q' y u)) fun x v hx =>
      hg x v y u _ hx hy (hF x).1 (hF x).2

/-- Uniting diagrams commutes with forgetting a blob of the second one. -/
theorem IsUnion.forget_right (hR' : ∀ b, b ∈ R' ↔ (∃ a ∈ Q, a.push h.isPart = b) ∨
      ∃ a ∈ P', a.push (IsSum.symm h).isPart = b) {a : Blob Y}
    (hQ : ∀ b, b ∈ Q' ↔ b = a ∨ b ∈ P')
    {f : U.Labels C Q →ₗ[K] U.Labels C' Q' →ₗ[K] U.Labels C'' R}
    {g : U.Labels C Q →ₗ[K] U.Labels C' P' →ₗ[K] U.Labels C'' R'} (hf : IsUnion i j f)
    (hg : IsUnion i j g) {r : U.Labels C' Q' →ₗ[K] U.Labels C' P'}
    {r' : U.Labels C'' R →ₗ[K] U.Labels C'' R'} (hr : IsForget a r)
    (hr' : IsForget (a.push (IsSum.symm h).isPart) r') : g.compl₂ r = f.compr₂ r' := by
  refine labels_hom_ext fun x v hx => labels_hom_ext fun y u hy => ?_
  have hF (y) := (S.restricts_sumEquiv_symm h (x, y)).symm
  rw [LinearMap.compr₂_apply, hf x v y u _ hx hy (hF y).2 (hF y).1]
  simp only [add_comm (S.pushLabels i v _)]
  exact (isExtension_sum (IsSum.symm h) (fun y x z hy hx hy' hx' => hC x y z hx hy hx' hy') hx
    hF).forget (by simpa [Blob.pushEmb, or_comm] using hR) hy hr hr' hQ
      (by simpa [Blob.pushEmb, or_comm] using hR') (g := g (U.diagram C Q x v)) fun y u hy =>
        (hg x v y u _ hx hy (hF y).2 (hF y).1).trans
          (congrArg _ (funext fun c => add_comm (S.pushLabels i v c) (S.pushLabels j u c)))

end Union

end PLBlob.LocalRelations

end
