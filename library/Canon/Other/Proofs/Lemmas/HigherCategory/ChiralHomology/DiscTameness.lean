import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInMembers
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SimplexContraction

/-!
# Moving discs along transports

When the fibres of the members of a tuple have transports along common paths, discs in the tuple
are moved along them, naturally in the discs. When a member has transports along the contraction
to each parameter, this deforms the space of finite sets of discs in it onto those over that
parameter, so it is tame.

## Main definitions

* `Canon.DiscsInMembers.move`: discs moved along transports.
* `Canon.FramedMember.HasTransports`: transports along all contractions.

## Main results

* `Canon.FramedMember.isWeakEquivalence_discsOver`: the inclusion of the discs over the parameter.
* `Canon.FramedMember.HasTransports.isTame`: tameness from transports.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Set
open scoped unitInterval

namespace Canon

variable {n : ℕ} {a : SimplexCategory}

namespace DiscsInMembers

variable {X X' Y : SegalGamma} {T : Fin Y.card → FramedMember n a} {N : Fin Y.card → ℕ}
  (hN : ∀ j, ∀ p ∈ (T j).carrier, ∀ i, N j ≤ i → p.1.1 i = 0)
  {path : C(TopologicalSimplex a.len × I, TopologicalSimplex a.len)}
  (Φ : ∀ j, Bordism.FibreTransport (Bordism.inclPoint (N j) ⁻¹' (T j).carrier) path)
  (hpath : ∀ s, path (s, 0) = s) {l : ℕ}

/-- The disc with a target, moved in the member of that target. -/
noncomputable def moveDisc (d : DiscsInMembers T X l) (u : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) : DiscMap n l :=
  (Φ ((d.map.toFun i).get (Option.isSome_iff_ne_none.2 h))).discMap (hN _) hpath
    (d.inside i h _ (Option.some_get _).symm) u

theorem moveDisc_eq (d : DiscsInMembers T X l) (u : C(TopologicalSimplex l, I)) {i : Fin X.card}
    (h : d.map.toFun i ≠ none) {j : Fin Y.card} (hj : d.map.toFun i = some j) :
    d.moveDisc hN Φ hpath u i h = (Φ j).discMap (hN j) hpath (d.inside i h j hj) u := by
  obtain rfl : (d.map.toFun i).get (Option.isSome_iff_ne_none.2 h) = j := by simp [hj]
  rfl

/-- Discs moved along transports, each in the member of its target. -/
noncomputable def move (d : DiscsInMembers T X l) (u : C(TopologicalSimplex l, I)) :
    DiscsInMembers T X l where
  map := d.map
  base := path.comp (d.base.prodMk u)
  disc := d.moveDisc hN Φ hpath u
  inside i h j hj := by
    rw [d.moveDisc_eq hN Φ hpath u h hj]
    exact (Φ j).liesIn_discMap (hN j) hpath _ u
  disjoint i i' h h' hne he x y s heq := by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    rw [d.moveDisc_eq hN Φ hpath u h hj, d.moveDisc_eq hN Φ hpath u h' (he ▸ hj)] at heq
    have hx := (d.inside i h j hj).mem x s
    have hy := (d.inside i' h' j (he ▸ hj)).mem y s
    have h₁ := congrArg (Bordism.inclLinear n (N j)) ((Φ j).injOn (d.base s) (u s)
      (Bordism.FibreTransport.proj_mem (hN j) hx) (Bordism.FibreTransport.proj_mem (hN j) hy)
      (Function.LeftInverse.injective Bordism.projLinear_inclLinear heq))
    refine d.disjoint i i' h h' hne he x y s ?_
    rwa [Bordism.FibreTransport.inclLinear_projLinear_of_mem (hN j) hx,
      Bordism.FibreTransport.inclLinear_projLinear_of_mem (hN j) hy] at h₁

theorem move_comap {l' : ℕ} (d : DiscsInMembers T X l) (u : C(TopologicalSimplex l, I))
    (v : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (d.comap v).move hN Φ hpath (u.comp v) = (d.move hN Φ hpath u).comap v :=
  rfl

theorem move_eq_self (d : DiscsInMembers T X l) (u : C(TopologicalSimplex l, I))
    (h : ∀ s, u s = 0 ∨ ∀ τ, path (d.base s, τ) = d.base s) : d.move hN Φ hpath u = d :=
  DiscsInMembers.ext rfl
    (ContinuousMap.ext fun s ↦ (h s).elim (fun h ↦ by simp [move, h, hpath]) fun h ↦ h (u s))
    fun i _ hi ↦ (Φ _).discMap_eq_self (hN _) hpath
      (d.inside i hi ((d.map.toFun i).get (Option.isSome_iff_ne_none.2 hi))
        (Option.some_get _).symm) u h

/-- Moving commutes with rectilinear embeddings of discs. -/
theorem move_precomp (d : DiscsInMembers T X l) (f : RectilinearFamily n X' X l)
    (u : C(TopologicalSimplex l, I)) :
    (d.precomp f).move hN Φ hpath u = (d.move hN Φ hpath u).precomp f := by
  refine DiscsInMembers.ext rfl rfl fun i h₁ h₂ ↦ ?_
  obtain ⟨c, hc, hc'⟩ := DiscsInOpens.exists_of_comp_ne_none h₂
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hc'
  refine ((d.precomp f).moveDisc_eq hN Φ hpath u h₁ (j := j)
    (Option.bind_eq_some_iff.2 ⟨c, hc, hj⟩)).trans (Eq.trans ?_ (congrArg
      (fun D : DiscMap n l ↦ D.precomp (f.single i) (f.isActive_single i))
      (d.moveDisc_eq hN Φ hpath u _ (j := j) (by simp only [hc, Option.get_some]; exact hj)).symm))
  exact (Φ j).discMap_precomp (hN j) hpath _ u _ _

end DiscsInMembers

namespace FramedMember

open Bordism

/-- The time of a homotopy towards the identity given by a simplex of `Δ[1]`. -/
noncomputable def deformParam {L : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj L) :
    C(TopologicalSimplex L.unop.len, I) :=
  (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp (edgeParam t)

theorem deformParam_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (t : (Δ[1] : SSet.{0}).obj L) :
    deformParam ((Δ[1] : SSet.{0}).map f t) =
      (deformParam t).comp (TopologicalSimplex.map f.unop) := by
  rw [deformParam, edgeParam_map]
  rfl

/-- The fibres of a member have transports along the contraction to each parameter. -/
def HasTransports (T : FramedMember n a) : Prop :=
  ∃ N, (∀ p ∈ T.carrier, ∀ j, N ≤ j → p.1.1 j = 0) ∧ ∀ p : TopologicalSimplex a.len,
    Nonempty (FibreTransport (inclPoint N ⁻¹' T.carrier) (TopologicalSimplex.contraction p))

/-- A member over a point has transports. -/
theorem hasTransports_of_len_eq_zero (T : FramedMember n a) (ha : a.len = 0) :
    T.HasTransports := by
  have : Subsingleton (TopologicalSimplex a.len) := by
    rw [ha]
    exact @Unique.instSubsingleton _ TopologicalSimplex.uniqueZero
  obtain ⟨N, hN, -⟩ := T.exists_chart
  refine ⟨N, hN, fun p ↦ ⟨{
    toFun := Prod.fst
    domain := univ
    isOpen_domain := isOpen_univ
    isSmoothAlongFibres := IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id
    mem_domain := fun _ _ _ ↦ trivial
    mem := fun q hq u ↦ by rwa [Subsingleton.elim (TopologicalSimplex.contraction p (q.2, u)) q.2]
    apply_zero := fun _ _ ↦ rfl
    stationary := fun _ _ _ _ ↦ rfl
    injOn := fun _ _ _ _ _ _ h ↦ h
    injective_fibreDeriv := fun q _ u v _ hv ↦ by
      have hd : fibreDeriv (fun x : ((Fin N → ℝ) × (Fin n → ℝ)) ×
          (TopologicalSimplex a.len × I) ↦ x.1) (q.1, (q.2, u)) =
          ContinuousLinearMap.id ℝ _ := fderiv_fun_id
      simpa [hd] using hv }⟩⟩

/-- With transports along paths to a parameter and constant there, the discs over that parameter
include into all discs by a weak equivalence. -/
theorem isWeakEquivalence_discsOver {T : FramedMember n a} {N : ℕ}
    (hN : ∀ p ∈ T.carrier, ∀ j, N ≤ j → p.1.1 j = 0)
    {path : C(TopologicalSimplex a.len × I, TopologicalSimplex a.len)}
    (Φ : FibreTransport (inclPoint N ⁻¹' T.carrier) path) (hpath : ∀ s, path (s, 0) = s)
    {p : TopologicalSimplex a.len} (hend : ∀ s, path (s, 1) = p)
    (hfix : ∀ τ, path (p, τ) = p) (X : SegalGamma) :
    IsWeakEquivalence (T.discsOver X p).ι := by
  let move {l : ℕ} (d : DiscsInMembers (Y := SegalGamma.mk 1) (fun _ ↦ T) X l)
      (u : C(TopologicalSimplex l, I)) :=
    d.move (N := fun _ ↦ N) (fun _ ↦ hN) (fun _ ↦ Φ) hpath u
  let r : T.discSpace X ⟶ (T.discsOver X p : SSet.{0}) :=
    { app := fun L ↦ ↾fun d ↦ ⟨⟨move d.1 (ContinuousMap.const _ 1), d.2⟩,
        ContinuousMap.ext fun s ↦ hend (d.1.base s)⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun d ↦
        Subtype.ext (Subtype.ext (d.1.move_comap _ _ hpath (ContinuousMap.const _ 1) _)) }
  let H : T.discSpace X ⊗ Δ[1] ⟶ T.discSpace X :=
    { app := fun L ↦ ↾fun x ↦ ⟨move x.1.1 (deformParam x.2), x.1.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
        show move (x.1.1.comap _) (deformParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [deformParam_map]
        exact x.1.1.move_comap _ _ hpath _ _) }
  have hid : (T.discsOver X p).ι ≫ r = 𝟙 _ :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (Subtype.ext
      (d.1.1.move_eq_self _ _ hpath _ fun s ↦ Or.inr fun τ ↦ by
        rw [show d.1.1.base s = p from DFunLike.congr_fun d.2 s]
        exact hfix τ))
  refine IsWeakEquivalence.of_homotopy_inverse _ r
    { h := CartesianMonoidalCategory.fst _ _, h₀ := ?_, h₁ := ?_,
      rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, h⟩, _⟩ ↦ h.elim }
    { h := H, h₀ := ?_, h₁ := ?_,
      rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, h⟩, _⟩ ↦ h.elim }
  · rw [hid]
    rfl
  · rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext ?_
    show move d.1 (deformParam _) = move d.1 _
    congr 1
    exact ContinuousMap.ext fun s ↦ Subtype.ext
      ((congrArg (fun x : ℝ ↦ 1 - x) (edgeParam_ι₀ d s)).trans (sub_zero 1))
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext ?_
    exact d.1.move_eq_self _ _ hpath _ fun s ↦ Or.inl (Subtype.ext
      ((congrArg (fun x : ℝ ↦ 1 - x) (edgeParam_ι₁ d s)).trans (sub_self 1)))

/-- A member with transports is tame. -/
theorem HasTransports.isTame {T : FramedMember n a} (h : T.HasTransports) : T.IsTame :=
  fun k p ↦ by
    obtain ⟨N, hN, hΦ⟩ := h
    obtain ⟨Φ⟩ := hΦ p
    exact isWeakEquivalence_discsOver hN Φ (TopologicalSimplex.contraction_zero p)
      (TopologicalSimplex.contraction_one p) (TopologicalSimplex.contraction_self p) _

end FramedMember

end Canon
