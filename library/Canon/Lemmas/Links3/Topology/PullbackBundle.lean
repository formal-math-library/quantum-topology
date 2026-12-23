import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Pullbacks of principal bundles

* `IsPrincipalBundle.pullback`: the pairs of a point of a space and a point of a principal bundle
  over its image in the base form a principal bundle over the space.
-/

open Topology Set

variable {G P X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G P] {π : P → X}

/-- The fibre product of a space `Y` over `X` with a principal bundle over `X` is a principal bundle
over `Y`, if the group acts on it through the second coordinate. -/
theorem IsPrincipalBundle.pullback (h : IsPrincipalBundle G π) (f : C(Y, X))
    [MulAction G {q : Y × P // π q.2 = f q.1}]
    (hs : ∀ (g : G) (q : {q : Y × P // π q.2 = f q.1}), (g • q).1 = (q.1.1, g • q.1.2)) :
    IsPrincipalBundle G fun q : {q : Y × P // π q.2 = f q.1} => q.1.1 := by
  classical
  intro y
  obtain ⟨e, hy, he⟩ := h (f y)
  let inv (z : Y × G) : {q : Y × P // π q.2 = f q.1} :=
    if hz : f z.1 ∈ e.baseSet then
      ⟨(z.1, e.toOpenPartialHomeomorph.symm (f z.1, z.2)), e.proj_symm_apply' hz⟩
    else ⟨(z.1, (h.surjective (f z.1)).choose), (h.surjective (f z.1)).choose_spec⟩
  have hinv (z : Y × G) (hz : f z.1 ∈ e.baseSet) :
      (inv z).1 = (z.1, e.toOpenPartialHomeomorph.symm (f z.1, z.2)) :=
    congrArg Subtype.val (dif_pos hz)
  have hsrc (q : {q : Y × P // π q.2 = f q.1}) (hq : f q.1.1 ∈ e.baseSet) : q.1.2 ∈ e.source :=
    e.mem_source.2 (q.2 ▸ hq)
  refine ⟨{
    toFun := fun q => (q.1.1, (e q.1.2).2)
    invFun := inv
    source := {q | f q.1.1 ∈ e.baseSet}
    target := (f ⁻¹' e.baseSet) ×ˢ univ
    map_source' := fun q hq => ⟨hq, mem_univ _⟩
    map_target' := fun z hz => by
      change f (inv z).1.1 ∈ e.baseSet
      rw [hinv z hz.1]
      exact hz.1
    left_inv' := fun q hq => by
      refine Subtype.ext ((hinv (q.1.1, (e q.1.2).2) hq).trans (Prod.ext rfl ?_))
      change e.toOpenPartialHomeomorph.symm (f q.1.1, (e q.1.2).2) = q.1.2
      rw [← q.2]
      exact e.symm_apply_mk_proj (hsrc q hq)
    right_inv' := fun z hz => by
      rw [hinv z hz.1, e.apply_symm_apply' hz.1]
    open_source := e.open_baseSet.preimage
      (f.continuous.comp (continuous_fst.comp continuous_subtype_val))
    open_target := (e.open_baseSet.preimage f.continuous).prod isOpen_univ
    continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
      (e.toOpenPartialHomeomorph.continuousOn_toFun.comp
        (continuous_snd.comp continuous_subtype_val).continuousOn hsrc).snd
    continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
      (continuousOn_fst.prodMk (e.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((f.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun z hz => e.mem_target.2 hz.1)).congr fun z hz => hinv z hz.1
    baseSet := f ⁻¹' e.baseSet
    open_baseSet := e.open_baseSet.preimage f.continuous
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun q _ => rfl }, hy, fun q hq g => ?_⟩
  obtain ⟨h1, h2⟩ : (g • q).1.1 = q.1.1 ∧ (g • q).1.2 = g • q.1.2 := Prod.ext_iff.1 (hs g q)
  refine ⟨?_, Prod.ext h1 ?_⟩
  · change f (g • q).1.1 ∈ e.baseSet
    rwa [h1]
  · change (e (g • q).1.2).2 = (e q.1.2).2 * g⁻¹
    rw [h2, (he q.1.2 (hsrc q hq) g).2]
