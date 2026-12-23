import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Operations on correspondences of boundary path classes

A correspondence of the path classes between boundary points moves to new boundary points along
classes that lead to the old ones, once it respects small paths between new points. So it extends
over a surface glued to the boundary, passes to a boundary pushed off by a homotopy, and restricts
to subspaces whose classes inject and whose images correspond.

## Main definitions

* `Canon.BoundaryPathIso.transport`
* `Canon.BoundaryPathIso.unionSurface`: a surface glued to the boundary.
* `Canon.BoundaryPathIso.pullback`
* `Canon.BoundaryPathIso.restrict`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic renaming Quotient.mk → cls

namespace Canon

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- Classes of paths between two points and between the ends of classes from them correspond. -/
def conjClassEquiv {x y a c : M} (f : Quotient x a) (g : Quotient y c) :
    Quotient x y ≃ Quotient a c where
  toFun γ := f.symm.trans (γ.trans g)
  invFun δ := f.trans (δ.trans g.symm)
  left_inv γ := by
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  right_inv δ := by
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

/-- Conjugation respects composition. -/
theorem conjClassEquiv_trans {x y z a c d : M} (f : Quotient x a) (g : Quotient y c)
    (h : Quotient z d) (γ : Quotient x y) (δ : Quotient y z) :
    conjClassEquiv f h (γ.trans δ) = (conjClassEquiv f g γ).trans (conjClassEquiv g h δ) := by
  show f.symm.trans ((γ.trans δ).trans h) =
    (f.symm.trans (γ.trans g)).trans (g.symm.trans (δ.trans h))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc g g.symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem map_trans' {N : Type*} [TopologicalSpace N] {x y z : N} (g : C(N, M))
    (γ : Quotient x y) (δ : Quotient y z) : (γ.trans δ).map g = (γ.map g).trans (δ.map g) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk c => ?_
  exact (congrArg cls (Path.map_trans a c g.continuous))

private theorem map_refl' {N : Type*} [TopologicalSpace N] (x : N) (g : C(N, M)) :
    (Quotient.refl x).map g = Quotient.refl (g x) :=
  congrArg cls (Path.ext rfl)

variable {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [TopologicalSpace B'] {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')}

/-- Compatibility with boundary paths may be checked on small paths. -/
theorem BoundaryPathIso.compat_of_local (Θ : BoundaryPathIso i i' b) {j : C(B, M)}
    {j' : C(B', M')} {b₂ : C(B, B')} {foot : B → A} (f : ∀ z, Quotient (j z) (i (foot z)))
    (f' : ∀ z, Quotient (j' (b₂ z)) (i' (b (foot z))))
    (hloc : ∀ z, ∃ O ∈ 𝓝 z, ∀ (x y : B) (α : Path x y), (∀ t, α t ∈ O) →
      Θ.toEquiv (foot x) (foot y) (conjClassEquiv (f x) (f y) ((cls α).map j)) =
        conjClassEquiv (f' x) (f' y) (((cls α).map b₂).map j'))
    {x y : B} (α : Quotient x y) :
    Θ.toEquiv (foot x) (foot y) (conjClassEquiv (f x) (f y) (α.map j)) =
      conjClassEquiv (f' x) (f' y) ((α.map b₂).map j') := by
  induction α using Path.Homotopic.Quotient.ind with | mk η => ?_
  let q : ∀ z ∈ (univ : Set B), Quotient x z → Prop := fun z _ p =>
    Θ.toEquiv (foot x) (foot z) (conjClassEquiv (f x) (f z) (p.map j)) =
      conjClassEquiv (f' x) (f' z) ((p.map b₂).map j')
  have key := apply_trans_eq_of_local q (fun z _ => ?_) (mem_univ x) (mem_univ y)
    (Quotient.refl x) η fun _ => mem_univ _
  · have h0 : q x (mem_univ x) (Quotient.refl x) := by
      have h1 := Θ.map_boundary (foot x) (foot x) (Quotient.refl _)
      simp only [q, map_refl'] at h1 ⊢
      simpa [conjClassEquiv] using h1
    rw [Path.Homotopic.Quotient.refl_trans] at key
    exact Eq.mpr key h0
  obtain ⟨O, hO, hsmall⟩ := hloc z
  refine ⟨O, hO, fun a c _ _ p ε hε => propext ?_⟩
  simp only [q, map_trans']
  rw [conjClassEquiv_trans (f x) (f a) (f c), Θ.map_trans, hsmall a c ε fun t => (hε t).1,
    conjClassEquiv_trans (f' x) (f' a) (f' c)]
  constructor
  · intro h
    have := congrArg (fun r => r.trans (conjClassEquiv (f' a) (f' c)
      (((cls ε).map b₂).map j')).symm) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this
  · intro h
    rw [h]

/-- A correspondence moved to new boundary points along classes leading to the old ones. -/
def BoundaryPathIso.transport (Θ : BoundaryPathIso i i' b) {j : C(B, M)} {j' : C(B', M')}
    {b₂ : C(B, B')} {foot : B → A} (f : ∀ z, Quotient (j z) (i (foot z)))
    (f' : ∀ z, Quotient (j' (b₂ z)) (i' (b (foot z))))
    (hcompat : ∀ {x y : B} (α : Quotient x y),
      Θ.toEquiv (foot x) (foot y) (conjClassEquiv (f x) (f y) (α.map j)) =
        conjClassEquiv (f' x) (f' y) ((α.map b₂).map j')) :
    BoundaryPathIso j j' b₂ where
  toEquiv x y := ((conjClassEquiv (f x) (f y)).trans (Θ.toEquiv _ _)).trans
    (conjClassEquiv (f' x) (f' y)).symm
  map_trans x y z γ δ := by
    refine (conjClassEquiv (f' x) (f' z)).injective ?_
    rw [conjClassEquiv_trans (f' x) (f' y) (f' z)]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [conjClassEquiv_trans (f x) (f y) (f z), Θ.map_trans]
  map_boundary x y α := by
    refine (conjClassEquiv (f' x) (f' y)).injective ?_
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hcompat α

/-- A correspondence pulled back along maps homotopic to the old inclusions. -/
def BoundaryPathIso.pullback (Θ : BoundaryPathIso i i' b) {j : C(B, M)} {j' : C(B', M')}
    {b₂ : C(B, B')} (r : C(B, A)) (F : ContinuousMap.Homotopy j (i.comp r))
    (F' : ContinuousMap.Homotopy (j'.comp b₂) (i'.comp (b.comp r))) :
    BoundaryPathIso j j' b₂ :=
  Θ.transport (foot := r) (fun z => cls (F.evalAt z)) (fun z => cls (F'.evalAt z)) fun {x y} α => by
    induction α using Path.Homotopic.Quotient.ind with | mk η => ?_
    have h1 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F η)
    have h2 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F' η)
    simp only [Path.Homotopic.Quotient.mk_trans] at h1 h2
    have e1 : conjClassEquiv (cls (F.evalAt x)) (cls (F.evalAt y)) ((cls η).map j) =
        ((cls η).map r).map i := by
      show (cls (F.evalAt x)).symm.trans ((cls (η.map j.continuous)).trans (cls (F.evalAt y))) = _
      rw [h1, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
      rfl
    have e2 : conjClassEquiv (cls (F'.evalAt x)) (cls (F'.evalAt y)) (((cls η).map b₂).map j') =
        (((cls η).map r).map b).map i' := by
      show (cls (F'.evalAt x)).symm.trans
        ((cls (η.map (j'.comp b₂).continuous)).trans (cls (F'.evalAt y))) = _
      rw [h2, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
      rfl
    rw [e1, e2, Θ.map_boundary]

/-- A correspondence moves along a homotopy of the boundary map, the classes conjugated by its
tracks. -/
theorem BoundaryPathIso.exists_along_homotopy (Θ : BoundaryPathIso i i' b) {b₂ : C(A, A')}
    (H : ContinuousMap.Homotopy (i'.comp b) (i'.comp b₂)) :
    ∃ Θ₂ : BoundaryPathIso i i' b₂, ∀ x y γ, Θ₂.toEquiv x y γ =
      (cls (H.evalAt x)).symm.trans ((Θ.toEquiv x y γ).trans (cls (H.evalAt y))) := by
  refine ⟨Θ.pullback (ContinuousMap.id A) (ContinuousMap.Homotopy.refl i) H.symm,
    fun x y γ => ?_⟩
  have h0 : ∀ z, cls ((ContinuousMap.Homotopy.refl i).evalAt z) = Quotient.refl (i z) :=
    fun z => congrArg cls (Path.ext rfl)
  have hz : ∀ z, cls (H.symm.evalAt z) = (cls (H.evalAt z)).symm := fun z =>
    congrArg cls (Path.ext rfl)
  show (cls (H.symm.evalAt x)).trans ((Θ.toEquiv x y
      ((cls ((ContinuousMap.Homotopy.refl i).evalAt x)).symm.trans
        (γ.trans (cls ((ContinuousMap.Homotopy.refl i).evalAt y))))).trans
      (cls (H.symm.evalAt y)).symm) = _
  rw [h0, h0, hz, hz, ← Path.Homotopic.Quotient.mk_symm (H.evalAt y),
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
    Path.symm_symm]
  simp

/-- A correspondence restricts to subspaces whose classes inject, with corresponding images. -/
def BoundaryPathIso.restrict {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    {k : C(P, M)} {k' : C(P', M')} {j : C(A, P)} {j' : C(A', P')}
    (Θ : BoundaryPathIso (k.comp j) (k'.comp j') b)
    (hinj : ∀ x y, Function.Injective fun γ : Quotient (j x) (j y) => γ.map k)
    (hinj' : ∀ x y, Function.Injective fun γ : Quotient (j' (b x)) (j' (b y)) => γ.map k')
    (hrange : ∀ x y (γ : Quotient (k (j x)) (k (j y))),
      (∃ δ : Quotient (j x) (j y), δ.map k = γ) ↔
        ∃ δ : Quotient (j' (b x)) (j' (b y)), δ.map k' = Θ.toEquiv x y γ) :
    BoundaryPathIso j j' b where
  toEquiv x y := ((Equiv.ofInjective _ (hinj x y)).trans
    ((Θ.toEquiv x y).subtypeEquiv
      (q := (· ∈ Set.range fun δ : Quotient (j' (b x)) (j' (b y)) => δ.map k')) (hrange x y))).trans
      (Equiv.ofInjective _ (hinj' x y)).symm
  map_trans x y z γ δ := by
    refine hinj' x z ((Equiv.apply_ofInjective_symm (hinj' x z) _).trans ?_)
    refine Eq.trans ?_ (map_trans' k' _ _).symm
    show Θ.toEquiv x z ((γ.trans δ).map k) = _
    erw [Equiv.apply_ofInjective_symm (hinj' x y), Equiv.apply_ofInjective_symm (hinj' y z),
      map_trans' k γ δ]
    exact Θ.map_trans x y z _ _
  map_boundary x y α := by
    refine hinj' x y ((Equiv.apply_ofInjective_symm (hinj' x y) _).trans ?_)
    induction α using Path.Homotopic.Quotient.ind with | mk η => ?_
    exact Θ.map_boundary x y (cls η)

private theorem map_symm' {N : Type*} [TopologicalSpace N] {x y : N} (g : C(N, M))
    (γ : Quotient x y) : γ.symm.map g = (γ.map g).symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  exact congrArg cls (Path.ext rfl)

/-- The inclusion of a subset. -/
private def incl (S : Set M) : C(S, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {A₀ B₀ : Set M} {U' : Type*} [TopologicalSpace U']

/-- A correspondence on a part of the boundary, compatible on the paths in a surface glued to it
between the common points, respects all paths in the union: near a common point each of the two
is locally path connected and small sets carry one class between two points. -/
theorem BoundaryPathIso.compat_union {iU' : C(U', M')}
    {bU : C((A₀ ∪ B₀ : Set M), U')}
    (Θ : BoundaryPathIso
      ((incl (A₀ ∪ B₀)).comp ⟨inclusion subset_union_left, continuous_inclusion _⟩) iU'
      (bU.comp ⟨inclusion subset_union_left, continuous_inclusion _⟩))
    (hA : IsClosed A₀) (hB : IsClosed B₀)
    {foot : ↥(A₀ ∪ B₀) → A₀}
    (ξ : ∀ z, Path z (⟨foot z, .inl (foot z).2⟩ : ↥(A₀ ∪ B₀)))
    (hξA : ∀ z : ↥(A₀ ∪ B₀), (z : M) ∈ A₀ → ∀ t, ξ z t = z)
    (hξB : ∀ z : ↥(A₀ ∪ B₀), (z : M) ∉ A₀ → ∀ t, (ξ z t : M) ∈ B₀)
    (hglue : ∀ (a c : A₀) (P : Path (⟨a, .inl a.2⟩ : ↥(A₀ ∪ B₀)) ⟨c, .inl c.2⟩),
      (∀ t, (P t : M) ∈ B₀) →
      Θ.toEquiv a c ((cls P).map (incl (A₀ ∪ B₀))) =
        ((cls P).map bU).map iU')
    (hsmall : ∀ x : ↥(A₀ ∪ B₀), (x : M) ∈ A₀ ∩ B₀ → ∃ V, ∃ O ∈ 𝓝 x, O ⊆ V ∧
      (∀ y ∈ O, (y : M) ∈ A₀ → JoinedIn (V ∩ Subtype.val ⁻¹' A₀) x y) ∧
      (∀ y ∈ O, (y : M) ∈ B₀ → JoinedIn (V ∩ Subtype.val ⁻¹' B₀) x y) ∧
      ∀ (y z : ↥(A₀ ∪ B₀)) (η η' : Path y z), (∀ t, η t ∈ V) → (∀ t, η' t ∈ V) →
        (η.map (incl (A₀ ∪ B₀)).continuous).Homotopic (η'.map (incl (A₀ ∪ B₀)).continuous) ∧
          (η.map (iU'.comp bU).continuous).Homotopic (η'.map (iU'.comp bU).continuous))
    {x y : ↥(A₀ ∪ B₀)} (α : Quotient x y) :
    Θ.toEquiv (foot x) (foot y)
        (conjClassEquiv ((cls (ξ x)).map (incl _))
          ((cls (ξ y)).map (incl _)) (α.map (incl _))) =
      conjClassEquiv (((cls (ξ x)).map bU).map iU')
        (((cls (ξ y)).map bU).map iU') ((α.map bU).map iU') := by
  let ι : C(A₀, ↥(A₀ ∪ B₀)) := ⟨inclusion subset_union_left, continuous_inclusion _⟩
  -- a class between old points is good when the correspondence respects it
  let Good : ∀ a c : A₀, Quotient (ι a) (ι c) → Prop := fun a c P =>
    Θ.toEquiv a c (P.map (incl _)) = (P.map bU).map iU'
  have hinA : ∀ {a c : A₀} (P : Path (ι a) (ι c)), (∀ t, (P t : M) ∈ A₀) →
      Good a c (cls P) := fun {a c} P hP => by
    let η : Path a c := ⟨⟨fun t => ⟨P t, hP t⟩, by fun_prop⟩,
      Subtype.ext (by simp [ι]),
      Subtype.ext (by simp [ι])⟩
    have h := Θ.map_boundary a c (cls η)
    exact (congrArg (fun r => Θ.toEquiv a c r) (congrArg cls
      (Path.ext rfl))).trans (h.trans (congrArg cls (Path.ext rfl)))
  have hgood : ∀ {u v : ↥(A₀ ∪ B₀)} (P : Quotient u v),
      Good (foot u) (foot v) ((cls (ξ u)).symm.trans
          (P.trans (cls (ξ v)))) →
      Θ.toEquiv (foot u) (foot v)
          (conjClassEquiv ((cls (ξ u)).map (incl _))
            ((cls (ξ v)).map (incl _)) (P.map (incl _))) =
        conjClassEquiv (((cls (ξ u)).map bU).map iU')
          (((cls (ξ v)).map bU).map iU') ((P.map bU).map iU') :=
    fun {u v} P hP => by
    simp only [Good] at hP
    simp only [map_trans', map_symm'] at hP
    exact hP
  refine Θ.compat_of_local (fun z => (cls (ξ z)).map (incl _))
    (fun z => ((cls (ξ z)).map bU).map iU') (fun z => ?_) α
  -- the conjugate of a path that stays in the boundary or in the surface
  have hpure : ∀ {u v : ↥(A₀ ∪ B₀)} (η : Path u v),
      (∀ t, (η t : M) ∈ A₀) ∨ (∀ t, (η t : M) ∈ B₀) →
      Good (foot u) (foot v) (cls ((ξ u).symm.trans (η.trans (ξ v)))) := by
    intro u v η hη
    have hin : ∀ {S : Set M}, (∀ t, (η t : M) ∈ S) → (∀ t, (ξ u t : M) ∈ S) →
        (∀ t, (ξ v t : M) ∈ S) → ∀ t, (((ξ u).symm.trans (η.trans (ξ v))) t : M) ∈ S := by
      intro S h1 h2 h3 t
      have ht : ((ξ u).symm.trans (η.trans (ξ v))) t ∈
          range ((ξ u).symm.trans (η.trans (ξ v))) := mem_range_self t
      rw [Path.trans_range, Path.trans_range, Path.symm_range] at ht
      rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
      exacts [h2 r, h1 r, h3 r]
    rcases hη with hη | hη
    · have hu : (u : M) ∈ A₀ := by simpa using hη 0
      have hv : (v : M) ∈ A₀ := by simpa using hη 1
      exact hinA _ (hin hη (fun t => by rw [hξA u hu]; exact hu)
        fun t => by rw [hξA v hv]; exact hv)
    · have hu : (u : M) ∈ B₀ := by simpa using hη 0
      have hv : (v : M) ∈ B₀ := by simpa using hη 1
      have hb : ∀ w : ↥(A₀ ∪ B₀), (w : M) ∈ B₀ → ∀ t, (ξ w t : M) ∈ B₀ := fun w hw t => by
        by_cases hwA : (w : M) ∈ A₀
        · rw [hξA w hwA]; exact hw
        · exact hξB w hwA t
      exact hglue _ _ _ (hin hη (hb u hu) (hb v hv))
  have hpath : ∀ {u v : ↥(A₀ ∪ B₀)} (η : Path u v),
      (∀ t, (η t : M) ∈ A₀) ∨ (∀ t, (η t : M) ∈ B₀) →
      Θ.toEquiv (foot u) (foot v)
          (conjClassEquiv ((cls (ξ u)).map (incl _))
            ((cls (ξ v)).map (incl _))
            ((cls η).map (incl _))) =
        conjClassEquiv (((cls (ξ u)).map bU).map iU')
          (((cls (ξ v)).map bU).map iU')
          (((cls η).map bU).map iU') :=
    fun {u v} η hη => hgood _ (by simpa using hpure η hη)
  by_cases hzA : (z : M) ∈ A₀
  swap
  · exact ⟨Subtype.val ⁻¹' A₀ᶜ, (hA.isOpen_compl.preimage continuous_subtype_val).mem_nhds hzA,
      fun u v η hη => hpath η (.inr fun t => (η t).2.resolve_left (hη t))⟩
  by_cases hzB : (z : M) ∈ B₀
  swap
  · exact ⟨Subtype.val ⁻¹' B₀ᶜ, (hB.isOpen_compl.preimage continuous_subtype_val).mem_nhds hzB,
      fun u v η hη => hpath η (.inl fun t => (η t).2.resolve_right (hη t))⟩
  obtain ⟨V, O, hO, hOV, hjA, hjB, hone⟩ := hsmall z ⟨hzA, hzB⟩
  refine ⟨O, hO, fun u v η hη => ?_⟩
  -- two steps through the common point
  have hstep : ∀ w ∈ O, ∃ γ : Path z w, (∀ t, γ t ∈ V) ∧
      ((∀ t, (γ t : M) ∈ A₀) ∨ ∀ t, (γ t : M) ∈ B₀) := fun w hw => by
    rcases w.2 with h | h
    · obtain ⟨γ, hγ⟩ := hjA w hw h
      exact ⟨γ, fun t => (hγ t).1, .inl fun t => (hγ t).2⟩
    · obtain ⟨γ, hγ⟩ := hjB w hw h
      exact ⟨γ, fun t => (hγ t).1, .inr fun t => (hγ t).2⟩
  obtain ⟨γu, hγu, hu⟩ := hstep u (by simpa using hη 0)
  obtain ⟨γv, hγv, hv⟩ := hstep v (by simpa using hη 1)
  have hu' : (∀ t, (γu.symm t : M) ∈ A₀) ∨ ∀ t, (γu.symm t : M) ∈ B₀ :=
    hu.imp (fun h t => h _) fun h t => h _
  obtain ⟨hM, hM'⟩ := hone u v η (γu.symm.trans γv) (fun t => hOV (hη t)) fun t => by
    have ht : (γu.symm.trans γv) t ∈ range (γu.symm.trans γv) := mem_range_self t
    rw [Path.trans_range, Path.symm_range] at ht
    rcases ht with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hγu r, hγv r]
  rw [← Path.Homotopic.Quotient.eq] at hM hM'
  have e1 : (cls η).map (incl _) =
      ((cls γu.symm).map (incl _)).trans
        ((cls γv).map (incl _)) := by
    rw [← map_trans', ← Path.Homotopic.Quotient.mk_trans]
    exact hM
  have e2 : ((cls η).map bU).map iU' =
      (((cls γu.symm).map bU).map iU').trans
        (((cls γv).map bU).map iU') := by
    rw [← map_trans', ← map_trans', ← Path.Homotopic.Quotient.mk_trans]
    exact hM'
  rw [e1, e2, conjClassEquiv_trans _ ((cls (ξ z)).map (incl _)),
    Θ.map_trans, hpath _ hu', hpath _ hv, ← conjClassEquiv_trans]

/-- A correspondence extended over a surface glued to the boundary. -/
def BoundaryPathIso.unionSurface {iU' : C(U', M')} {bU : C((A₀ ∪ B₀ : Set M), U')}
    (Θ : BoundaryPathIso
      ((incl (A₀ ∪ B₀)).comp ⟨inclusion subset_union_left, continuous_inclusion _⟩) iU'
      (bU.comp ⟨inclusion subset_union_left, continuous_inclusion _⟩))
    {foot : ↥(A₀ ∪ B₀) → A₀} (ξ : ∀ z, Path z (⟨foot z, .inl (foot z).2⟩ : ↥(A₀ ∪ B₀)))
    (hcompat : ∀ {x y : ↥(A₀ ∪ B₀)} (α : Quotient x y),
      Θ.toEquiv (foot x) (foot y)
          (conjClassEquiv ((cls (ξ x)).map (incl _))
            ((cls (ξ y)).map (incl _)) (α.map (incl _))) =
        conjClassEquiv (((cls (ξ x)).map bU).map iU')
          (((cls (ξ y)).map bU).map iU') ((α.map bU).map iU')) :
    BoundaryPathIso (incl (A₀ ∪ B₀)) iU' bU :=
  Θ.transport (fun z => (cls (ξ z)).map (incl _))
    (fun z => ((cls (ξ z)).map bU).map iU') hcompat

end Canon
