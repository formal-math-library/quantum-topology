/-
The state sum does not depend on the positive numberings.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.Numbering
import Canon.Lemmas.RelativeModular.StateSum.Bridge.FaceBasesIndependence
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance

/-!
# Independence of the numberings

Two positive numberings differ by even permutations at every tetrahedron. The graph of a
tetrahedron is relabelled by the permutation, dual bases at the faces move along with it and the
modified 6j-symbol is invariant under the relabelling.

## Main results

* `TuraevViro.HTriangulation.renumberFaceBases`: the dual bases moved along a renumbering.
* `TuraevViro.HTriangulation.stateSum_eq_of_numbering`: independence of the numbering and the
  dual bases.
-/

open CategoryTheory MonoidalCategory StringDiagram
open scoped Manifold

universe w₁ w v u

open Lean Meta Elab Term in
/-- A statement about every H-triangulation `H`, with the parameters of its type implicit. -/
local elab "forall_triangulation% " p:term : term => do
  let c ← mkConstWithFreshMVarLevels ``TuraevViro.HTriangulation
  forallTelescope (← inferType c) fun xs _ =>
    withLocalDecl `H BinderInfo.implicit (mkAppN c xs) fun H => do
      let e ← elabType p
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      withNewBinderInfos (xs.map fun x => (x.fvarId!, BinderInfo.implicit)) do
        mkForallFVars (xs.push H) e

namespace TuraevViro.HTriangulation

open CategoryTheory.PivotalCategoryB CategoryTheory.PivotalCategoryB.TetrahedralLabelling
  RelativeModular in
/-- A renumbering relabels the graph. -/
private theorem labelling_eq_relabel : forall_triangulation%
    ∀ {C : Type u} {c : H.tri.Edge → C} {ε : H.EdgeDirection}
      {π π' : H.tri.Tet → Equiv.Perm (Fin 4)} {σ : H.tri.Tet → alternatingGroup (Fin 4)}
      (_ : ∀ t, π' t = π t * (σ t).1) (t : H.tri.Tet),
      H.labelling c ε t (π' t) = (H.labelling c ε t (π t)).relabel (σ t) := by
  intros
  rename_i hσ _
  have hopp : ∀ (σ : alternatingGroup (Fin 4)) (a b : Fin 4),
      oppositeEdge (σ.1 a) (σ.1 b) = (σ.1 (oppositeEdge a b).1, σ.1 (oppositeEdge a b).2) := by
    decide +kernel
  simp only [labelling, TetrahedralLabelling.relabel, TetrahedralLabelling.mk.injEq]
  funext a b h
  simp [hσ, hopp]

end TuraevViro.HTriangulation

noncomputable section

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L L' : TetrahedralLabelling C} {σ : alternatingGroup (Fin 4)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The ends of a relabelled graph. -/
theorem ends_of_eq_relabel (h : L' = L.relabel σ) (τ : alternatingGroup (Fin 4)) :
    L'.ends τ = L.ends (σ * τ) := by
  subst h
  rfl

/-- A vector of a graph seen on the relabelled graph. -/
def relabelVector (h : L' = L.relabel σ) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace (σ * τ)) : L'.multiplicitySpace τ :=
  φ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) (ends_of_eq_relabel h τ).symm)

/-- Relabelling commutes with the cyclic isomorphisms. -/
theorem relabelVector_cyclicMap (h : L' = L.relabel σ) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace (σ * τ)) :
    L'.cyclicMap τ (relabelVector h τ φ) =
      relabelVector h (τ * turn) (L.cyclicMap (σ * τ) φ) := by
  subst h
  exact (congrArg ((L.relabel σ).cyclicMap τ) (Category.comp_id φ)).trans
    (Category.comp_id _).symm

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Relabelling keeps the modified 6j-symbol. -/
theorem modifiedSixJ_relabelVector {A : ObjectProperty C} {d : C → k}
    (hd : ModifiedTrace.IsPairwiseAmbidextrous k A d) (h : L' = L.relabel σ)
    (hL : ∀ a b h, A (L.edgeEnd a b h).1) (x : ∀ τ, L.multiplicitySpace τ)
    (hx : L.IsSymmetrized x) :
    L'.modifiedSixJ k A d (fun τ => relabelVector h τ (x (σ * τ))) = L.modifiedSixJ k A d x := by
  subst h
  refine Eq.trans (congrArg _ (funext fun τ => ?_)) (hd.isRelabelInvariant σ L hL x hx)
  exact Category.comp_id _

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling

namespace TuraevViro.HTriangulation

open PivotalCategoryB RelativeModular
open TetrahedralLabelling (turn relabelVector)

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}
  {C : Type u} [Category.{v} C] {c : H.tri.Edge → C} {ε : H.EdgeDirection}
  {π π' : H.tri.Tet → Equiv.Perm (Fin 4)} {σ : H.tri.Tet → alternatingGroup (Fin 4)}

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] (c ε) in
/-- Side vectors moved along a renumbering. -/
def renumberSide (hσ : ∀ t, π' t = π t * (σ t).1) {f : H.tri.Face} {s : Bool}
    (x : H.SideVectors c ε π f s) : H.SideVectors c ε π' f s :=
  fun t τ h => relabelVector (labelling_eq_relabel hσ t) τ
    (x t (σ t * τ) (h.trans (by rw [hσ]; rfl)))

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Moved symmetrised vectors are symmetrised. -/
theorem isSymmetrizedSide_renumberSide (hσ : ∀ t, π' t = π t * (σ t).1) {f : H.tri.Face}
    {s : Bool} {x : H.SideVectors c ε π f s} (hx : H.IsSymmetrizedSide c ε π x) :
    H.IsSymmetrizedSide c ε π' (renumberSide c ε hσ x) := fun t τ h =>
  (congrArg (relabelVector _ (τ * turn)) (hx t (σ t * τ) (h.trans (by rw [hσ]; rfl)))).trans
    (TetrahedralLabelling.relabelVector_cyclicMap _ _ _).symm

omit [PivotalCategoryB C] in
/-- Side vectors at equal first edges. -/
theorem sideVectors_congr {f : H.tri.Face} {s : Bool} (x : H.SideVectors c ε π f s) (t : H.tri.Tet)
    {τ τ' : alternatingGroup (Fin 4)} (e : τ = τ') (h : H.tri.side (f, s) = (t, π t (τ.1 0)))
    (h' : H.tri.side (f, s) = (t, π t (τ'.1 0))) :
    x t τ h = x t τ' h' ≫
      eqToHom (congrArg (fun ρ => rowObj (endRow id ((H.labelling c ε t (π t)).ends ρ))) e.symm) :=
        by
  subst e
  exact (Category.comp_id _).symm

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}
  [AddCommGroup G]

/-- Dual bases at the faces moved along a renumbering. -/
def renumberFaceBases (hσ : ∀ t, π' t = π t * (σ t).1) (B : H.FaceBases k 𝒞 X d c ε π) :
    H.FaceBases k 𝒞 X d c ε π' where
  dim := B.dim
  vec f s i := renumberSide c ε hσ (B.vec f s i)
  symmetrized f s i := isSymmetrizedSide_renumberSide hσ (B.symmetrized f s i)
  span f s x hx := by
    have hσ' : ∀ t, π t = π' t * ((σ t)⁻¹).1 := fun t => by simp [hσ]
    obtain ⟨a, ha⟩ := B.span f s (renumberSide c ε hσ' x) (isSymmetrizedSide_renumberSide hσ' hx)
    refine ⟨a, fun t τ h => ?_⟩
    have h' : H.tri.side (f, s) = (t, π t ((σ t * τ).1 0)) := h.trans (by rw [hσ]; rfl)
    have e₁ := congrArg (relabelVector (labelling_eq_relabel hσ t) τ) (ha t (σ t * τ) h')
    simp only [renumberSide, relabelVector, Preadditive.sum_comp, Linear.smul_comp] at e₁ ⊢
    refine Eq.trans ?_ e₁
    rw [sideVectors_congr x t (inv_mul_cancel_left (σ t) τ) _ h]
    simp
  dual f i j t τ h := by
    have h' : H.tri.side (f, false) = (t, π t ((σ t * τ).1 0)) := h.trans (by rw [hσ]; rfl)
    obtain ⟨t', ρ, hρ, h₁, h₂, he, hp⟩ := B.dual f i j t (σ t * τ) h'
    have hρ' : ∀ a, π' t' (((σ t')⁻¹ * ρ).1 a) = π t' (ρ.1 a) := fun a => by simp [hσ]
    have hL := labelling_eq_relabel (c := c) (ε := ε) hσ t
    have hedge : ∀ a b (hab : a ≠ b), (H.labelling c ε t (π' t)).edgeEnd (τ.1 a) (τ.1 b)
        (τ.1.injective.ne hab) = (H.labelling c ε t (π t)).edgeEnd ((σ t * τ).1 a)
          ((σ t * τ).1 b) ((σ t * τ).1.injective.ne hab) := fun a b hab => by
      rw [hL]
      rfl
    refine ⟨t', (σ t')⁻¹ * ρ, hρ.trans (Prod.ext rfl (hρ' 0).symm), (hρ' 1).trans (h₁.trans ?_),
      (hρ' 2).trans (h₂.trans ?_), ?_, ?_⟩
    · simp [hσ]
    · simp [hσ]
    · rw [TetrahedralLabelling.ends_of_eq_relabel (labelling_eq_relabel hσ t') _,
        mul_inv_cancel_left, he, hedge 0 2 (by decide), hedge 0 3 (by decide),
        hedge 0 1 (by decide)]
    · rw [← hp]
      have key : ∀ {e₁ e₂ e₃ e₁' e₂' e₃' : C × Bool} (_ : e₁' = e₁) (_ : e₂' = e₂) (_ : e₃' = e₃)
          (φ : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
          (ψ : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))
          (hr : [e₁, e₂, e₃] = [e₁', e₂', e₃'])
          (hs : [flipEnd e₃, flipEnd e₂, flipEnd e₁] = [flipEnd e₃', flipEnd e₂', flipEnd e₁']),
          thetaPairing k (IsGenericSimple k 𝒞 X) d
              (φ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) hr))
              (ψ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) hs)) =
            thetaPairing k (IsGenericSimple k 𝒞 X) d φ ψ := by
        rintro _ _ _ _ _ _ rfl rfl rfl φ ψ hr hs
        rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
      refine Eq.trans ?_ (key (hedge 0 1 (by decide)) (hedge 0 3 (by decide))
        (hedge 0 2 (by decide)) _ _
        (by rw [hedge 0 1 (by decide), hedge 0 3 (by decide), hedge 0 2 (by decide)])
        (by rw [hedge 0 1 (by decide), hedge 0 3 (by decide), hedge 0 2 (by decide)]))
      congr 1
      simp only [renumberSide, relabelVector]
      rw [sideVectors_congr (B.vec f true j) t' (mul_inv_cancel_left (σ t') ρ) _ hρ]
      simp only [Category.assoc, eqToHom_trans]

/-- A state of an admissible colouring colours every edge by a generic simple object. -/
private theorem isGenericSimple_of_state {Φ : H.Colouring G} {A : RepresentativeSystem k 𝒞 X}
    (hΦ : Φ.IsAdmissible X) {c : H.tri.Edge → C}
    (hc : c ∈ H.states Φ ε A) (e : H.tri.Edge) : IsGenericSimple k 𝒞 X (c e) := by
  have hs : ∀ i : Σ g, A.reps g, ModifiedTrace.IsSimple k (i.2 : C) :=
    fun i => A.isSimple i.1 i.2 i.2.2
  obtain ⟨t, x, y, h, hf, rfl⟩ : ∃ (t : H.tri.Tet) (x y : Fin 4) (h : x ≠ y),
      ε.forward t x y ∧ H.edgeBetween t x y h = e := by
    first
      | exact H.exists_forward ε e
      | (obtain ⟨⟨t, s, hs⟩, rfl⟩ := Quot.exists_rep e
         obtain ⟨x, y, h, rfl⟩ := Finset.card_eq_two.1 hs
         cases hf : ε.forward t x y
         · exact ⟨t, y, x, h.symm, by rw [ε.forward_swap t x y h, hf]; rfl,
             congrArg (H.tri.edge t) (Subtype.ext (Finset.pair_comm y x))⟩
         · exact ⟨t, x, y, h, hf, rfl⟩)
  have hm := hc t x y h hf
  exact ⟨hs ⟨_, _, hm⟩, _, hΦ t x y h, A.mem_degree _ _ hm⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {b : C → k} {Φ : H.Colouring G}
  {A : RepresentativeSystem k 𝒞 X}

/-- The state sum does not depend on the positive numbering and the dual bases. -/
theorem stateSum_eq_of_numbering (hC : IsAmbidextrousSpherical k 𝒞 X d)
    (hb : IsStateSumWeight k 𝒞 X b) (hΦ : Φ.IsAdmissible X)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H.tri.IsPositiveNumbering o π')
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
    (B' : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π') :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 = H.stateSum o d b Φ hΦ ε π' hπ' A B' hC.1 := by
  let σ : H.tri.Tet → alternatingGroup (Fin 4) := fun t =>
    ⟨(π t)⁻¹ * π' t, Equiv.Perm.mem_alternatingGroup.2 (IsPositiveNumbering.sign_inv_mul hπ hπ' t)⟩
  have hσ : ∀ t, π' t = π t * (σ t).1 := fun t => by simp [σ]
  rw [stateSum_eq_of_faceBases hC hb hΦ hπ' B' fun c hc => renumberFaceBases hσ (B c hc)]
  refine finsum_congr fun c => congrArg _ ?_
  refine Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun t _ => ?_
  let x := fun τ : alternatingGroup (Fin 4) =>
    (B c.1 c.2).vec (H.tri.side.symm (t, π t (τ.1 0))).1 (H.tri.side.symm (t, π t (τ.1 0))).2
      (r _) t τ (H.tri.side.apply_symm_apply _)
  have key : ∀ p p' (τ : alternatingGroup (Fin 4)) (h : H.tri.side p = (t, π t (τ.1 0)))
      (h' : H.tri.side p' = (t, π t (τ.1 0))), p = p' →
      (B c.1 c.2).vec p.1 p.2 (r p.1) t τ h = (B c.1 c.2).vec p'.1 p'.2 (r p'.1) t τ h' := by
    rintro p _ τ h h' rfl
    rfl
  have hx : (H.labelling c.1 ε t (π t)).IsSymmetrized x := fun τ =>
    (key _ _ _ _ ((H.tri.side.apply_symm_apply _).trans
      (by rw [TetrahedralLabelling.turn_mul_apply_zero]))
      (congrArg H.tri.side.symm (by rw [TetrahedralLabelling.turn_mul_apply_zero]))).trans
    ((B c.1 c.2).symmetrized _ _ _ t τ (H.tri.side.apply_symm_apply _))
  refine (TetrahedralLabelling.modifiedSixJ_relabelVector hC.isPairwiseAmbidextrous
    (labelling_eq_relabel hσ t) (fun a b h => isGenericSimple_of_state hΦ c.2 _) x
      hx).symm.trans
    (congrArg _ (funext fun τ => ?_))
  have key' : ∀ p p' (h : H.tri.side p = (t, π t ((σ t * τ).1 0)))
      (h' : H.tri.side p' = (t, π' t (τ.1 0))), p = p' →
      relabelVector (labelling_eq_relabel hσ t) τ ((B c.1 c.2).vec p.1 p.2 (r p.1) t (σ t * τ) h) =
        renumberSide c.1 ε hσ ((B c.1 c.2).vec p'.1 p'.2 (r p'.1)) t τ h' := by
    rintro p _ h h' rfl
    rfl
  exact key' _ (H.tri.side.symm (t, π' t (τ.1 0))) (H.tri.side.apply_symm_apply _)
    (H.tri.side.apply_symm_apply _) (congrArg H.tri.side.symm (by rw [hσ]; rfl))

end TuraevViro.HTriangulation

end
