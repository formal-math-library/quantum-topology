/-
Tests for the mutation of a 3-manifold.
-/
import Canon.Manifold3.Mutation
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Surface.Hyperelliptic.Sanity
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Lemmas.Surface.ClosedSurfaceInvolution
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TorusMappingClass
import Canon.Lemmas.Surface.GenusTwoHoleTwist

/-!
# Tests for `Manifold3.IsMutation`

* The gluing: in the glued space the point `e x` of the first piece is the point `e (h x)` of the
  second piece; a point of the first piece and a point of the second piece are glued only in
  this way; a point of the surface which the twist moves is not glued to itself; each piece sits
  in the glued space.
* What a mutation carries: the class of the twist is a hyperelliptic involution, the surface is a
  copy of `S` which lies in both pieces and on the boundary of both, its complement is not
  connected, and it separates its own component; the mutation contains the two pieces, glued
  along the surface after the twist and nowhere else.
* Independence of the choices: if the surface has a collar in the second piece, the mutation
  depends on the twist only through its mapping class; another identification of the surface
  with `S` conjugates the twist, and so changes nothing when the class of the twist commutes with
  the class of the change.
* The mutation is determined up to homeomorphism by the surface, the pieces and the twist, and a
  space homeomorphic to a mutation is one.  It does not matter which piece carries the twist:
  the pieces may change places if the twist is replaced by its inverse.  A mutation of a compact
  space is compact.
* A twist that extends to a homeomorphism of the second piece changes nothing: then the space is
  its own mutation.
* Examples: the product `S × ℝ` of a closed oriented surface of genus two with the line, cut
  along the slice at height zero, is its own mutation, for every representative of a
  hyperelliptic involution; such representatives exist on every such surface; the slice has a
  collar, so that two representatives of one class have the same mutations; the standard surface
  of genus two in space with its half turn `(x, y, z) ↦ (x, -y, -z)`.
* Non-examples: the compact space `S × [0, 1]` is not a mutation of `S × ℝ` along the slice; the
  regluing after a twist by a diffeomorphism whose class is not a hyperelliptic involution is
  not a mutation, although the space got is again `S × ℝ`; on the standard surface the Dehn twist
  round a hole commutes with the half turn and is not the twist of a mutation; a surface does not
  separate itself, so the surface `S` has no mutation along itself; the slice at a height other
  than zero is not the surface along which the two halves meet; a piece with nothing near the
  surface but the surface is not a side of it, as the slice with a far point added to `S × ℝ`.
-/

namespace Manifold3

open scoped Manifold ContDiff
open Set Topology Function Surface

/-! ### The gluing -/

section Glue

variable {S M : Type*} {e : S → M} {h : S → S} {P Q : Set M}

/-- Value.  In the glued space the point `e x` of the first piece is the point `e (h x)` of the
second piece. -/
theorem IsMutation.mk_inl_eq_mk_inr (x : S) (hP : e x ∈ P) (hQ : e (h x) ∈ Q) :
    Quot.mk (IsMutation.glueRel e h P Q) (Sum.inl ⟨e x, hP⟩) =
      Quot.mk (IsMutation.glueRel e h P Q) (Sum.inr ⟨e (h x), hQ⟩) :=
  GluePieces.mk_inl_eq_mk_inr (fun _ _ => Iff.rfl) x hP hQ

/-- Property.  A point of the first piece and a point of the second piece are glued exactly
when they are `e x` and `e (h x)` for one point `x` of the surface. -/
theorem IsMutation.mk_inl_eq_mk_inr_iff (he : Injective e) (hh : Injective h) {p : P} {q : Q} :
    Quot.mk (IsMutation.glueRel e h P Q) (Sum.inl p) =
        Quot.mk (IsMutation.glueRel e h P Q) (Sum.inr q) ↔
      ∃ x, (p : M) = e x ∧ (q : M) = e (h x) :=
  GluePieces.mk_inl_eq_mk_inr_iff (fun _ _ => Iff.rfl) he hh

/-- Non-example.  A point of the surface which the twist moves is not glued to itself: the two
copies of `e x` in the two pieces stay apart. -/
theorem IsMutation.mk_inl_ne_mk_inr (he : Injective e) (hh : Injective h) {x : S}
    (hx : h x ≠ x) (hP : e x ∈ P) (hQ : e x ∈ Q) :
    Quot.mk (IsMutation.glueRel e h P Q) (Sum.inl ⟨e x, hP⟩) ≠
      Quot.mk (IsMutation.glueRel e h P Q) (Sum.inr ⟨e x, hQ⟩) := by
  intro h1
  obtain ⟨y, hy1, hy2⟩ := (IsMutation.mk_inl_eq_mk_inr_iff he hh).1 h1
  have h2 : x = y := he hy1
  have h3 : x = h y := he hy2
  exact hx (by rw [h2] at h3 ⊢; exact h3.symm)

/-- Property.  The first piece sits in the glued space: no two of its points are glued. -/
theorem IsMutation.mk_inl_injective (he : Injective e) (hh : Injective h) :
    Injective fun p : P => Quot.mk (IsMutation.glueRel e h P Q) (Sum.inl p) :=
  GluePieces.mk_inl_injective (fun _ _ => Iff.rfl) he hh

/-- Property.  The second piece sits in the glued space: no two of its points are glued. -/
theorem IsMutation.mk_inr_injective (he : Injective e) (hh : Injective h) :
    Injective fun q : Q => Quot.mk (IsMutation.glueRel e h P Q) (Sum.inr q) :=
  GluePieces.mk_inr_injective (fun _ _ => Iff.rfl) he hh

end Glue

/-! ### What a mutation carries -/

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : ClosedOriented S 2}
  {τ : diffeoGroup Sg.orientation (∅ : Set S)} {M : Type*} [TopologicalSpace M] {e : S → M}
  {P Q : Set M} {M' : Type*} [TopologicalSpace M'] {M'' : Type*} [TopologicalSpace M'']

/-- Property.  The twist of a mutation represents a hyperelliptic involution. -/
theorem IsMutation.isHyperellipticInvolution (h : IsMutation Sg τ e P Q M') :
    IsHyperellipticInvolution Sg (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) :=
  h.1

/-- Property.  The surface of a mutation is a copy of `S` in `M`: the identification `e` is
injective. -/
theorem IsMutation.injective (h : IsMutation Sg τ e P Q M') : Injective e :=
  h.2.1.injective

/-- Property.  A mutation contains the two pieces, glued along the surface after the twist and
nowhere else: there are continuous injective maps of `P` and of `Q` into `M'` whose images cover
`M'`, and a point `p` of `P` and a point `q` of `Q` have the same image exactly when `p = e x`
and `q = e (τ x)` for a point `x` of the surface. -/
theorem IsMutation.exists_maps (h : IsMutation Sg τ e P Q M') :
    ∃ (i : P → M') (j : Q → M'), Continuous i ∧ Continuous j ∧ Injective i ∧ Injective j ∧
      range i ∪ range j = univ ∧
      ∀ (p : P) (q : Q), i p = j q ↔ ∃ x, (p : M) = e x ∧ (q : M) = e ((τ : S ≃ₜ S) x) := by
  obtain ⟨-, he, -, -, -, -, -, -, ⟨φ⟩⟩ := h
  have hτ : Injective ((τ : S ≃ₜ S) : S → S) := (τ : S ≃ₜ S).injective
  refine ⟨fun p => φ.symm (Quot.mk _ (Sum.inl p)), fun q => φ.symm (Quot.mk _ (Sum.inr q)),
    φ.symm.continuous.comp (continuous_quot_mk.comp continuous_inl),
    φ.symm.continuous.comp (continuous_quot_mk.comp continuous_inr),
    φ.symm.injective.comp (IsMutation.mk_inl_injective he.injective hτ),
    φ.symm.injective.comp (IsMutation.mk_inr_injective he.injective hτ), ?_, fun p q => ?_⟩
  · refine eq_univ_of_forall fun m => ?_
    obtain ⟨a, ha⟩ := Quot.exists_rep (φ m)
    rcases a with p | q
    · exact Or.inl ⟨p, (congrArg φ.symm ha).trans (φ.symm_apply_apply m)⟩
    · exact Or.inr ⟨q, (congrArg φ.symm ha).trans (φ.symm_apply_apply m)⟩
  · rw [φ.symm.injective.eq_iff]
    exact IsMutation.mk_inl_eq_mk_inr_iff he.injective hτ

/-- Property.  The surface of a mutation lies in both pieces. -/
theorem IsMutation.range_subset (h : IsMutation Sg τ e P Q M') : range e ⊆ P ∧ range e ⊆ Q := by
  obtain ⟨-, -, -, -, -, hF, -⟩ := h
  rw [← hF]
  exact ⟨inter_subset_left, inter_subset_right⟩

/-- Property.  The surface of a mutation lies on the boundary of both pieces. -/
theorem IsMutation.range_subset_frontier (h : IsMutation Sg τ e P Q M') :
    range e ⊆ frontier P ∧ range e ⊆ frontier Q := by
  obtain ⟨-, -, -, -, -, hF, hP', hQ', -⟩ := h
  have hsubP : range e ⊆ P := hF ▸ inter_subset_left
  have hsubQ : range e ⊆ Q := hF ▸ inter_subset_right
  have hPQ' : P \ range e ⊆ Qᶜ := fun m hm hmQ => hm.2 (hF ▸ ⟨hm.1, hmQ⟩)
  have hQP' : Q \ range e ⊆ Pᶜ := fun m hm hmP => hm.2 (hF ▸ ⟨hmP, hm.1⟩)
  constructor
  · intro m hm
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure (hsubP hm), closure_mono hQP' (hQ' hm)⟩
  · intro m hm
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure (hsubQ hm), closure_mono hPQ' (hP' hm)⟩

/-- Property.  The surface of a mutation separates: its complement is not connected, being the
union of the two disjoint non-empty open sets `P` minus the surface and `Q` minus the surface. -/
theorem IsMutation.not_isPreconnected_compl (h : IsMutation Sg τ e P Q M') :
    ¬ IsPreconnected (range e)ᶜ := by
  obtain ⟨-, -, hP, hQ, hPQ, hF, hP', hQ', -⟩ := h
  intro hconn
  obtain ⟨s⟩ : Nonempty S := Sg.isOfType.nonempty
  obtain ⟨p, hpP, hpF⟩ : (P \ range e).Nonempty :=
    closure_nonempty_iff.1 ⟨e s, hP' (mem_range_self s)⟩
  obtain ⟨q, hqQ, hqF⟩ : (Q \ range e).Nonempty :=
    closure_nonempty_iff.1 ⟨e s, hQ' (mem_range_self s)⟩
  have hpQ : p ∉ Q := fun hp => hpF (hF ▸ ⟨hpP, hp⟩)
  have hqP : q ∉ P := fun hq => hqF (hF ▸ ⟨hq, hqQ⟩)
  have hcover : (range e)ᶜ ⊆ Qᶜ ∪ Pᶜ := by
    intro m hm
    by_cases hmQ : m ∈ Q
    · exact Or.inr fun hmP => hm (hF ▸ ⟨hmP, hmQ⟩)
    · exact Or.inl hmQ
  obtain ⟨m, -, hm1, hm2⟩ := hconn Qᶜ Pᶜ hQ.isOpen_compl hP.isOpen_compl hcover
    ⟨p, hpF, hpQ⟩ ⟨q, hqF, hqP⟩
  exact ((hPQ ▸ mem_univ m : m ∈ P ∪ Q)).elim hm2 hm1

/-- Property.  The surface of a mutation separates its own component of `M`, if the components
of `M` are open, as those of a manifold are: the component of a point of the surface is not
connected any more when the surface is taken out of it. -/
theorem IsMutation.not_isPreconnected_connectedComponent_diff [LocallyConnectedSpace M]
    (h : IsMutation Sg τ e P Q M') (x : S) :
    ¬ IsPreconnected (connectedComponent (e x) \ range e) := by
  obtain ⟨-, -, hP, hQ, hPQ, hF, hP', hQ', -⟩ := h
  have hsubP : range e ⊆ P := hF ▸ inter_subset_left
  have hsubQ : range e ⊆ Q := hF ▸ inter_subset_right
  have hPQ' : P \ range e ⊆ Qᶜ := fun m hm hmQ => hm.2 (hF ▸ ⟨hm.1, hmQ⟩)
  have hQP' : Q \ range e ⊆ Pᶜ := fun m hm hmP => hm.2 (hF ▸ ⟨hmP, hm.1⟩)
  refine GluePieces.not_isPreconnected_connectedComponent_diff (U := Qᶜ) (V := Pᶜ)
    hQ.isOpen_compl hP.isOpen_compl ?_ ?_ (fun m hm => closure_mono hPQ' (hP' hm))
    (fun m hm => closure_mono hQP' (hQ' hm)) ?_ ?_ (mem_range_self x)
  · exact Set.disjoint_left.2 fun m hmQ hmP => ((hPQ ▸ mem_univ m : m ∈ P ∪ Q)).elim hmP hmQ
  · intro m hm
    by_cases hmQ : m ∈ Q
    · exact Or.inr fun hmP => hm (hF ▸ ⟨hmP, hmQ⟩)
    · exact Or.inl hmQ
  · exact Set.disjoint_left.2 fun m hm hmQ => hmQ (hsubQ hm)
  · exact Set.disjoint_left.2 fun m hm hmP => hmP (hsubP hm)

/-- Property.  The mutation is determined up to homeomorphism by the surface, the pieces and the
twist. -/
theorem IsMutation.nonempty_homeomorph (h : IsMutation Sg τ e P Q M')
    (h' : IsMutation Sg τ e P Q M'') : Nonempty (M' ≃ₜ M'') := by
  obtain ⟨φ⟩ := h.2.2.2.2.2.2.2.2
  obtain ⟨ψ⟩ := h'.2.2.2.2.2.2.2.2
  exact ⟨φ.trans ψ.symm⟩

/-- Property.  A space homeomorphic to a mutation is a mutation, for the same surface, pieces
and twist. -/
theorem IsMutation.of_homeomorph (h : IsMutation Sg τ e P Q M') (φ : M' ≃ₜ M'') :
    IsMutation Sg τ e P Q M'' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨ψ⟩⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨φ.symm.trans ψ⟩⟩

/-- Property.  It does not matter which of the two pieces carries the twist: a mutation for the
pieces `P`, `Q` and the twist `τ` is a mutation for the pieces `Q`, `P` and the inverse twist,
which represents a hyperelliptic involution too. -/
theorem IsMutation.symm (h : IsMutation Sg τ e P Q M') : IsMutation Sg τ⁻¹ e Q P M' := by
  obtain ⟨⟨τ', hτ', hc⟩, he, hP, hQ, hPQ, hF, hP', hQ', ⟨φ⟩⟩ := h
  have h1 : τ' * τ' = 1 := by
    apply Subtype.ext
    ext x
    exact hτ'.1 x
  have h2 : (QuotientGroup.mk τ' : Mod Sg.orientation (∅ : Set S)) = QuotientGroup.mk τ⁻¹ := by
    rw [QuotientGroup.mk_inv, ← hc, ← QuotientGroup.mk_inv, inv_eq_of_mul_eq_one_left h1]
  obtain ⟨ψ⟩ := GluePieces.nonempty_homeomorph_quot_swap
    (r := IsMutation.glueRel e (τ : S ≃ₜ S) P Q)
    (r' := IsMutation.glueRel e ((τ⁻¹ : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) Q P)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun x => (τ : S ≃ₜ S).symm_apply_apply x) (fun x => (τ : S ≃ₜ S).apply_symm_apply x)
  exact ⟨⟨τ', hτ', h2⟩, he, hQ, hP, (union_comm Q P).trans hPQ, (inter_comm Q P).trans hF, hQ',
    hP', ⟨φ.trans ψ⟩⟩

/-- Property.  A mutation of a compact space is compact. -/
theorem IsMutation.compactSpace [CompactSpace M] (h : IsMutation Sg τ e P Q M') :
    CompactSpace M' := by
  obtain ⟨-, -, hP, hQ, -, -, -, -, ⟨φ⟩⟩ := h
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
  exact φ.symm.compactSpace

/-- Property.  A twist that extends to a homeomorphism of the second piece changes nothing: if
some homeomorphism `T` of `Q` is the twist `τ` on the surface, the space `M` is its own
mutation. -/
theorem isMutation_self_of_extends
    (hτ : IsHyperellipticInvolution Sg (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)))
    (he : IsEmbedding e) (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hF : P ∩ Q = range e) (hP' : range e ⊆ closure (P \ range e))
    (hQ' : range e ⊆ closure (Q \ range e)) (T : Q ≃ₜ Q)
    (hT : ∀ q : Q, ∀ x, (q : M) = e x → (T q : M) = e ((τ : S ≃ₜ S) x)) :
    IsMutation Sg τ e P Q M :=
  ⟨hτ, he, hP, hQ, hPQ, hF, hP', hQ',
    GluePieces.nonempty_homeomorph_quot_of_extends (fun _ _ => Iff.rfl) hP hQ hPQ hF T hT⟩

/-- Property, independence of the representative.  If the surface has a collar in the second
piece, the mutation depends on the twist only through its mapping class.  The collar is a
continuous injective map `κ` of `S × [0, 1]` into `Q` with `κ (x, 0) = e x` whose part below height
one is open in `Q`; a two-sided surface in a 3-manifold has one.  Then a mutation for the
representative `τ` is a mutation for every representative `τ'` of the same class: an isotopy
from `τ' τ⁻¹` to the identity is spread over the collar. -/
theorem IsMutation.of_mk_eq_mk [T2Space M] {τ' : diffeoGroup Sg.orientation (∅ : Set S)}
    (h : IsMutation Sg τ e P Q M')
    (hc : (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) = QuotientGroup.mk τ')
    (κ : S × unitInterval → M) (hκc : Continuous κ) (hκi : Injective κ) (hκQ : range κ ⊆ Q)
    (hκ0 : ∀ x, κ (x, 0) = e x) (hκo : ∃ U : Set M, IsOpen U ∧ U ∩ Q = κ '' {z | z.2 < 1}) :
    IsMutation Sg τ' e P Q M' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨φ⟩⟩ := h
  have : CompactSpace S := Sg.isOfType.compactSpace
  have : T2Space S := Sg.isOfType.t2Space
  obtain ⟨F, -, hFs, hF0, hF1⟩ := Mod.mk_eq_mk_iff.1 hc
  have hFc : Continuous fun p : ℝ × S => F p.1 p.2 := hFs.continuous
  have key : Nonempty (Quot (IsMutation.glueRel e (τ : S ≃ₜ S) P Q) ≃ₜ
      Quot (IsMutation.glueRel e (τ' : S ≃ₜ S) P Q)) := by
    refine GluePieces.nonempty_homeomorph_quot_of_isotopy (h := ((τ : S ≃ₜ S) : S → S))
      (h' := ((τ' : S ≃ₜ S) : S → S)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) κ hκc hκi hκQ
      hκ0 hκo (fun t => (τ : S ≃ₜ S).symm.trans (F (1 - t))) ?_ (fun x => ?_) (fun x => ?_)
    · exact hFc.comp ((continuous_const.sub continuous_fst).prodMk
        ((τ : S ≃ₜ S).symm.continuous.comp continuous_snd))
    · change F (1 - 0) ((τ : S ≃ₜ S).symm ((τ : S ≃ₜ S) x)) = (τ' : S ≃ₜ S) x
      rw [sub_zero, Homeomorph.symm_apply_apply, hF1]
    · change F (1 - 1) ((τ : S ≃ₜ S).symm x) = x
      rw [sub_self, hF0, Homeomorph.apply_symm_apply]
  obtain ⟨ψ⟩ := key
  exact ⟨hc ▸ h1, h2, h3, h4, h5, h6, h7, h8, ⟨φ.trans ψ⟩⟩

/-- Property, change of the identification.  Another identification of the surface with `S`,
got from `e` by an orientation preserving diffeomorphism `φ` of `S`, has the mutations of the
identification `e` for the conjugate twist `φ τ φ⁻¹`, which represents a hyperelliptic involution
too. -/
theorem IsMutation.comp_diffeo_iff (φ : diffeoGroup Sg.orientation (∅ : Set S)) :
    IsMutation Sg τ (e ∘ ((φ : S ≃ₜ S) : S → S)) P Q M' ↔
      IsMutation Sg (φ * τ * φ⁻¹) e P Q M' := by
  have hrange : range (e ∘ ((φ : S ≃ₜ S) : S → S)) = range e :=
    (φ : S ≃ₜ S).surjective.range_comp e
  have hrel : IsMutation.glueRel (e ∘ ((φ : S ≃ₜ S) : S → S)) (τ : S ≃ₜ S) P Q =
      IsMutation.glueRel e
        ((φ * τ * φ⁻¹ : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) P Q := by
    funext a b
    apply propext
    constructor
    · rintro ⟨p, q, x, rfl, rfl, hp, hq⟩
      refine ⟨p, q, (φ : S ≃ₜ S) x, rfl, rfl, hp, ?_⟩
      change (q : M) = e ((φ : S ≃ₜ S) ((τ : S ≃ₜ S) ((φ : S ≃ₜ S).symm ((φ : S ≃ₜ S) x))))
      rw [Homeomorph.symm_apply_apply]
      exact hq
    · rintro ⟨p, q, y, rfl, rfl, hp, hq⟩
      refine ⟨p, q, (φ : S ≃ₜ S).symm y, rfl, rfl, ?_, hq⟩
      change (p : M) = e ((φ : S ≃ₜ S) ((φ : S ≃ₜ S).symm y))
      rw [Homeomorph.apply_symm_apply]
      exact hp
  have hemb : IsEmbedding (e ∘ ((φ : S ≃ₜ S) : S → S)) ↔ IsEmbedding e := by
    constructor
    · intro he
      have h1 := he.comp (φ : S ≃ₜ S).symm.isEmbedding
      have h2 : (e ∘ ((φ : S ≃ₜ S) : S → S)) ∘ ((φ : S ≃ₜ S).symm : S → S) = e := by
        funext x
        exact congrArg e ((φ : S ≃ₜ S).apply_symm_apply x)
      rwa [h2] at h1
    · exact fun he => he.comp (φ : S ≃ₜ S).isEmbedding
  have hhyp : IsHyperellipticInvolution Sg
        (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) ↔
      IsHyperellipticInvolution Sg
        (QuotientGroup.mk (φ * τ * φ⁻¹) : Mod Sg.orientation (∅ : Set S)) := by
    constructor
    · exact fun h => h.conj (QuotientGroup.mk φ)
    · intro h
      have h1 := h.conj (QuotientGroup.mk φ)⁻¹
      have h2 : (QuotientGroup.mk φ : Mod Sg.orientation (∅ : Set S))⁻¹ *
          QuotientGroup.mk (φ * τ * φ⁻¹) * ((QuotientGroup.mk φ)⁻¹)⁻¹ = QuotientGroup.mk τ := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        group
      rwa [h2] at h1
  unfold IsMutation
  rw [hrange, hrel, hemb, hhyp]

/-- Property, independence of the identification.  If the class of the twist commutes with the
class of `φ`, as the class of the hyperelliptic involution of a surface of genus two does with
every class, and the surface has a collar in the second piece, then the identifications `e` and
`e ∘ φ` of the surface with `S` have the same mutations for the twist `τ`. -/
theorem IsMutation.comp_diffeo_iff_of_commute [T2Space M]
    (φ : diffeoGroup Sg.orientation (∅ : Set S))
    (hφ : Commute (QuotientGroup.mk φ : Mod Sg.orientation (∅ : Set S)) (QuotientGroup.mk τ))
    (κ : S × unitInterval → M) (hκc : Continuous κ) (hκi : Injective κ) (hκQ : range κ ⊆ Q)
    (hκ0 : ∀ x, κ (x, 0) = e x) (hκo : ∃ U : Set M, IsOpen U ∧ U ∩ Q = κ '' {z | z.2 < 1}) :
    IsMutation Sg τ (e ∘ ((φ : S ≃ₜ S) : S → S)) P Q M' ↔ IsMutation Sg τ e P Q M' := by
  have hc : (QuotientGroup.mk (φ * τ * φ⁻¹) : Mod Sg.orientation (∅ : Set S)) =
      QuotientGroup.mk τ := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hφ.eq,
      mul_inv_cancel_right]
  rw [IsMutation.comp_diffeo_iff]
  exact ⟨fun h => h.of_mk_eq_mk hc κ hκc hκi hκQ hκ0 hκo,
    fun h => h.of_mk_eq_mk hc.symm κ hκc hκi hκQ hκ0 hκo⟩

/-- Non-example.  A piece which has nothing near the surface but the surface itself is not a
side of it.  In a disjoint union of two spaces `X` and `Y`, with the surface in `X`, no set `Q`
inside the union of the surface and `Y` is the second piece of a mutation, whatever the first
piece: the points of the surface are not limits of points of `Y`. -/
theorem not_isMutation_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : S → X}
    {P Q : Set (X ⊕ Y)} (hQ : Q ⊆ range (Sum.inl ∘ e : S → X ⊕ Y) ∪ range Sum.inr) :
    ¬ IsMutation Sg τ (Sum.inl ∘ e : S → X ⊕ Y) P Q M' := by
  rintro ⟨-, -, -, -, -, -, -, hQ', -⟩
  obtain ⟨s⟩ : Nonempty S := Sg.isOfType.nonempty
  have h1 : Q \ range (Sum.inl ∘ e : S → X ⊕ Y) ⊆ range Sum.inr :=
    fun m hm => (hQ hm.1).resolve_left hm.2
  have h2 : (Sum.inl (e s) : X ⊕ Y) ∈ closure (range (Sum.inr : Y → X ⊕ Y)) :=
    closure_mono h1 (hQ' ⟨s, rfl⟩)
  rw [isClosed_range_inr.closure_eq] at h2
  obtain ⟨y, hy⟩ := h2
  exact Sum.inr_ne_inl hy

/-- Non-example.  A surface does not separate itself: the surface `S` has no mutation along
itself, whatever the pieces. -/
theorem not_isMutation_id (P Q : Set S) : ¬ IsMutation Sg τ (id : S → S) P Q M' := by
  rintro ⟨-, -, -, -, -, -, hP', -⟩
  obtain ⟨s⟩ : Nonempty S := Sg.isOfType.nonempty
  have h1 : s ∈ closure (P \ range (id : S → S)) := hP' (mem_range_self s)
  rw [range_id, sdiff_univ, closure_empty] at h1
  exact h1

end General

/-! ### The product of a surface of genus two with the line -/

section Product

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Example.  Let `S` be a closed oriented surface of genus two and `τ` a representative of a
hyperelliptic involution.  The slice `S × {0}` separates the 3-manifold `S × ℝ` into the halves
`S × (-∞, 0]` and `S × [0, ∞)`, and the mutation along it is `S × ℝ` again: the twist extends
over the upper half as `τ` at every height. -/
theorem isMutation_prod_real (Sg : ClosedOriented S 2)
    (τ : diffeoGroup Sg.orientation (∅ : Set S))
    (hτ : IsHyperellipticInvolution Sg (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S))) :
    IsMutation Sg τ (fun s : S => (s, (0 : ℝ))) {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2}
      (S × ℝ) :=
  ⟨hτ, GluePieces.isEmbedding_slice, GluePieces.isClosed_lower, GluePieces.isClosed_upper,
    GluePieces.lower_union_upper, GluePieces.lower_inter_upper,
    GluePieces.range_subset_closure_lower_diff, GluePieces.range_subset_closure_upper_diff,
    GluePieces.nonempty_homeomorph_prod_real (τ : S ≃ₜ S) (fun _ _ => Iff.rfl)⟩

/-- Example, existence.  For every closed oriented surface `S` of genus two the 3-manifold
`S × ℝ` has a mutation along the slice `S × {0}`: a representative of a hyperelliptic involution
exists, by the classification of surfaces. -/
theorem exists_isMutation_prod_real (Sg : ClosedOriented S 2) :
    ∃ τ : diffeoGroup Sg.orientation (∅ : Set S),
      IsMutation Sg τ (fun s : S => (s, (0 : ℝ))) {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2}
        (S × ℝ) := by
  obtain ⟨τ, h1, h2, -⟩ :=
    exists_involutive_ncard_fixedPoints_of_isOfType Sg.orientation Sg.isOfType
  exact ⟨τ, isMutation_prod_real Sg τ ⟨τ, ⟨h1, h2⟩, rfl⟩⟩

/-- Non-example.  The compact space `S × [0, 1]` is not the mutation of `S × ℝ` along the slice
`S × {0}`: that mutation is `S × ℝ`, which is not compact. -/
theorem not_isMutation_prod_real_unitInterval (Sg : ClosedOriented S 2)
    (τ : diffeoGroup Sg.orientation (∅ : Set S)) :
    ¬ IsMutation Sg τ (fun s : S => (s, (0 : ℝ))) {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2}
      (S × unitInterval) := by
  intro h
  have : Nonempty S := Sg.isOfType.nonempty
  have : CompactSpace S := Sg.isOfType.compactSpace
  obtain ⟨φ⟩ := h.nonempty_homeomorph (isMutation_prod_real Sg τ h.isHyperellipticInvolution)
  have : CompactSpace (S × ℝ) := φ.compactSpace
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace (S × ℝ)) this

/-- Non-example.  The slice at height one is not the surface of a mutation of `S × ℝ` with the
halves below and above height zero: these halves meet in the slice at height zero. -/
theorem not_isMutation_prod_real_slice_one (Sg : ClosedOriented S 2)
    (τ : diffeoGroup Sg.orientation (∅ : Set S)) {M' : Type*} [TopologicalSpace M'] :
    ¬ IsMutation Sg τ (fun s : S => (s, (1 : ℝ))) {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2}
      M' := by
  intro h
  obtain ⟨s⟩ : Nonempty S := Sg.isOfType.nonempty
  have h1 : ((s, (1 : ℝ)) : S × ℝ) ∈ {p : S × ℝ | p.2 ≤ 0} := h.range_subset.1 ⟨s, rfl⟩
  have h2 : (1 : ℝ) ≤ 0 := h1
  norm_num at h2

/-- Example of the independence of the representative.  In `S × ℝ` the slice at height zero has
the collar `S × [0, 1]` in the upper half.  So the mutations of `S × ℝ` along the slice are the
same for two representatives of one mapping class. -/
theorem isMutation_prod_real_iff_of_mk_eq_mk (Sg : ClosedOriented S 2)
    {τ τ' : diffeoGroup Sg.orientation (∅ : Set S)}
    (hc : (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) = QuotientGroup.mk τ')
    {M' : Type*} [TopologicalSpace M'] :
    IsMutation Sg τ (fun s : S => (s, (0 : ℝ))) {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2} M' ↔
      IsMutation Sg τ' (fun s : S => (s, (0 : ℝ))) {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2}
        M' := by
  have : T2Space S := Sg.isOfType.t2Space
  obtain ⟨h1, h2, h3, h4⟩ := GluePieces.collar_upper (S := S)
  exact ⟨fun h => h.of_mk_eq_mk hc _ h1 h2 h3 (fun _ => rfl)
      ⟨_, isOpen_lt continuous_snd continuous_const, h4⟩,
    fun h => h.of_mk_eq_mk hc.symm _ h1 h2 h3 (fun _ => rfl)
      ⟨_, isOpen_lt continuous_snd continuous_const, h4⟩⟩

/-- Non-example.  Add a far point to the product `S × ℝ`.  The whole product and the slice with
the far point are closed, cover the space and meet exactly in the slice, and neither is the slice
alone; but they are not the pieces of a mutation along the slice, because the slice does not cut
the far point off: no point of the slice is a limit of points of the second set outside it. -/
theorem not_isMutation_prod_real_sum_unit (Sg : ClosedOriented S 2)
    (τ : diffeoGroup Sg.orientation (∅ : Set S)) {M' : Type*} [TopologicalSpace M'] :
    ¬ IsMutation Sg τ (fun s : S => (Sum.inl (s, (0 : ℝ)) : (S × ℝ) ⊕ Unit)) (range Sum.inl)
      (range (fun s : S => (Sum.inl (s, (0 : ℝ)) : (S × ℝ) ⊕ Unit)) ∪ range Sum.inr) M' :=
  not_isMutation_sum (e := fun s : S => (s, (0 : ℝ))) subset_rfl

/-- Non-example.  The twist of a mutation has to represent a hyperelliptic involution.  On
every closed oriented surface `S` of genus two there is an orientation preserving diffeomorphism
`f`, a Dehn twist, for which cutting `S × ℝ` along the slice and gluing again after the twist `f`
gives a space homeomorphic to `S × ℝ`, and this regluing is not a mutation: the square of the
class of `f` is not trivial. -/
theorem exists_not_isMutation_prod_real (Sg : ClosedOriented S 2) :
    ∃ f : diffeoGroup Sg.orientation (∅ : Set S),
      Nonempty (S × ℝ ≃ₜ Quot (IsMutation.glueRel (fun s : S => (s, (0 : ℝ))) (f : S ≃ₜ S)
        {p : S × ℝ | p.2 ≤ 0} {p : S × ℝ | 0 ≤ p.2})) ∧
      ¬ IsMutation Sg f (fun s : S => (s, (0 : ℝ))) {p : S × ℝ | p.2 ≤ 0}
        {p : S × ℝ | 0 ≤ p.2} (S × ℝ) := by
  obtain ⟨-, f, -, -, -, -, hff⟩ :=
    exists_involutive_commute_of_isOfType_two Sg.orientation Sg.isOfType
  refine ⟨f, GluePieces.nonempty_homeomorph_prod_real (f : S ≃ₜ S) (fun _ _ => Iff.rfl), ?_⟩
  rintro ⟨⟨τ', hτ', hc⟩, -⟩
  apply hff
  have h1 : τ' * τ' = 1 := by
    apply Subtype.ext
    ext x
    exact hτ'.1 x
  have h2 : (QuotientGroup.mk (f * f) : Mod Sg.orientation (∅ : Set S)) = 1 := by
    rw [QuotientGroup.mk_mul, ← hc, ← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  have h3 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation ∅)
      ((f * f : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) 1 :=
    (QuotientGroup.eq_one_iff _).1 h2
  exact h3.homotopic

end Product

/-! ### The standard surface of genus two -/

/-- Example.  The standard surface `Σ` of genus two in space, with its half turn
`(x, y, z) ↦ (x, -y, -z)`: the 3-manifold `Σ × ℝ` is its own mutation along the slice `Σ × {0}`
for this representative of the hyperelliptic involution. -/
theorem isMutation_standard_prod_real :
    IsMutation (Hyperelliptic.standardClosedOriented 2) (Hyperelliptic.standardRotDiffeo 2)
      (fun s : standard 2 => (s, (0 : ℝ))) {p : standard 2 × ℝ | p.2 ≤ 0}
      {p : standard 2 × ℝ | 0 ≤ p.2} (standard 2 × ℝ) :=
  isMutation_prod_real _ _ ⟨Hyperelliptic.standardRotDiffeo 2,
    ⟨Hyperelliptic.standardRot_standardRot 2, Hyperelliptic.ncard_fixedPoints_standardRot 2⟩, rfl⟩

/-- Non-example.  It is not enough that the twist commutes with the hyperelliptic involution.  On
the standard surface `Σ` of genus two the Dehn twist round a hole commutes with the half turn,
but the square of its class is not trivial, so it does not represent the hyperelliptic
involution: the regluing of `Σ × ℝ` along the slice `Σ × {0}` after this Dehn twist is not a
mutation. -/
theorem not_isMutation_standard_dehnTwist :
    HoleTwist.twist * Hyperelliptic.standardRotDiffeo 2 =
        Hyperelliptic.standardRotDiffeo 2 * HoleTwist.twist ∧
      ¬ IsMutation (Hyperelliptic.standardClosedOriented 2) HoleTwist.twist
        (fun s : standard 2 => (s, (0 : ℝ))) {p : standard 2 × ℝ | p.2 ≤ 0}
        {p : standard 2 × ℝ | 0 ≤ p.2} (standard 2 × ℝ) := by
  refine ⟨HoleTwist.twist_mul_standardRotDiffeo, fun h => ?_⟩
  obtain ⟨τ', hτ', hc⟩ := h.isHyperellipticInvolution
  have h1 : τ' * τ' = 1 := Subtype.ext (Homeomorph.ext fun x => hτ'.1 x)
  have h2 : (QuotientGroup.mk τ' :
      Mod (Hyperelliptic.standardClosedOriented 2).orientation (∅ : Set (standard 2))) *
        QuotientGroup.mk τ' = 1 := by
    rw [← QuotientGroup.mk_mul, h1, QuotientGroup.mk_one]
  exact HoleTwist.mk_twist_mul_mk_twist_ne_one ((congrArg₂ (· * ·) hc.symm hc.symm).trans h2)

end Manifold3
