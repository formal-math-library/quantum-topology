/-
The components of a surface with open boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CappedParts
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Connected
import Canon.Lemmas.StatementNotions.OpenModuli.SmallFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings

/-!
# Components and universal covers

A surface with open boundaries is a union of finitely many components, and each has one filling
system or a universal cover with cusps. So an arc of a filling system can be moved off the arcs of a
smaller cut system, and every cut system in a filling system is a part of one that gives it.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_parts`
* `StatementNotions.OpenModuli.SurfaceFamily.IsFilling.exists_isCutSystem_sum`
-/

open Set Function Topology TopologicalSpace Manifold ChainFactorization
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : SurfaceFamily α β n)

/-- **The components** have one filling system or universal covers with cusps. -/
theorem exists_parts (b : ExtendedSimplex n) :
    ∃ (κ : Type) (_ : Finite κ) (V : κ → Opens X.carrier),
      (∀ a, IsClosed (V a : Set X.carrier)) ∧
      (Pairwise fun a a' => Disjoint (V a : Set X.carrier) (V a')) ∧ (∀ x, ∃ a, x ∈ V a) ∧
      ∀ a, HasFareySet (partStrips (X.collarStrip b) (V a)) := by
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨M, j, hj, hji, -, hjr, hM⟩ := (SurfaceFamily.isEnds ho).exists_cappedSurface (c := 3 / 2)
    (by norm_num) (by norm_num)
  have hrun := SurfaceFamily.runsAround_collarStrip (by norm_num) (by norm_num) hM
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M.carrier
  have hcl : ∀ a : ConnectedComponents M.carrier, IsClopen (ConnectedComponents.mk ⁻¹' {a}) :=
    fun a => (isClopen_discrete {a}).preimage ConnectedComponents.continuous_coe
  let U : ConnectedComponents M.carrier → Opens M.carrier := fun a => ⟨_, (hcl a).2⟩
  have hU : ∀ a, IsClosed (U a : Set M.carrier) := fun a => (hcl a).1
  let V : ConnectedComponents M.carrier → Opens X.carrier := fun a => M.openedPart hj (U a)
  have hV : ∀ a, IsClosed (V a : Set X.carrier) := fun a =>
    CappedSurface.isClosed_openedPart (hU a) hj
  have hd : Pairwise fun a a' => Disjoint (V a : Set X.carrier) (V a') := fun a a' haa' =>
    disjoint_left.2 fun x hx hx' => haa' (Eq.trans (Eq.symm hx) hx')
  have hcov : ∀ x, ∃ a, x ∈ V a := fun x => ⟨ConnectedComponents.mk (j x), rfl⟩
  obtain ⟨d, κ, hκ⟩ := X.exists_isCutSystem
  refine ⟨_, inferInstance, V, hV, hd, hcov, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  have hx : (U (x : ConnectedComponents M.carrier) : Set M.carrier) = connectedComponent x :=
    connectedComponents_preimage_singleton
  have : ConnectedSpace (M.part (hU x)).carrier :=
    isConnected_iff_connectedSpace.1 (hx ▸ isConnected_connectedComponent)
  have hj' := M.isLocalDiffeomorph_partMap (hU x) hj
  have hr' := M.range_partMap (hU x) hj hjr
  have hf' := (M.part (hU x)).mapsTo_free hj' hr'.le
  obtain ⟨y, hy, hyb⟩ := M.nonempty_inter_boundary hj hjr X.nonempty_freeBoundary x
  refine CappedSurface.hasFareySet (M := M.part (hU x)) (j := ⟨_, hj'.contMDiff.continuous⟩)
    ⟨⟨y, hx.ge hy⟩, ?_⟩ hj' (M.injective_partMap (hU x) hj hji) hr' hf' (fun i => ?_)
    (fun A hA => ?_) ?_
  · show _ ∈ (𝓡∂ 2).boundary (U x)
    rwa [ModelWithCorners.boundary_open]
  · obtain ⟨r, h | h⟩ := ((hrun i.1).part (hU x) hj
      (k := ⟨i.1, ((hrun i.1).range_subset_iff (hU x) hj).2 i.2⟩) (i := i)).exists_map_eq hf'
    exacts [⟨_, mem_iUnion.2 ⟨_, .inl rfl⟩, r, h⟩, ⟨_, mem_iUnion.2 ⟨_, .inr rfl⟩, r, h⟩]
  · obtain ⟨k, hA⟩ := mem_iUnion.1 hA
    let i : {i // range (M.cap i) ⊆ U x} := ⟨k.1, ((hrun k.1).range_subset_iff (hU x) hj).1 k.2⟩
    obtain ⟨r, h⟩ := ((hrun k.1).part (hU x) hj (k := k) (i := i)).exists_map_eq hf'
    obtain rfl | rfl := hA
    · exact ⟨i, r, h⟩
    · exact ⟨i, r, by rwa [ArcClass.reverse_reverse, or_comm]⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // range (κ i).toFun ⊆ V x}
    exact ⟨n, _, ((isCutSystem_iff_forall hV hd hcov κ).1 hκ x).comp_equiv e.symm⟩

variable {X} {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} {ι : Type} [Finite ι]
  {κ : ι → Strip X.carrier}

/-- **An arc of a filling system can be moved off the arcs of a smaller cut system.** -/
theorem IsFilling.exists_strip_mk_eq (hA : X.IsFilling A) (hκ : IsCutSystem κ)
    (hκA : arcClasses κ ⊆ A) (b : ExtendedSimplex n) {a : ArcClass ((𝓡∂ 2).boundary X.carrier)}
    (ha : a ∈ A) (ha' : a ∉ constantArcs ((𝓡∂ 2).boundary X.carrier) ∪
      arcClasses (X.collarStrip b) ∪ arcClasses κ) :
    ∃ d : Strip X.carrier, (∀ i, Disjoint (range d.arc.1) (range (κ i).arc.1)) ∧ .mk d.arc = a := by
  obtain ⟨P, _, V, hV, hd, hc, hP⟩ := X.exists_parts b
  obtain ⟨⟨p, a⟩, rfl⟩ := (bijective_partArcs hV hd hc).2 a
  obtain ⟨d, hdi, rfl⟩ := (hP p).exists_strip_mk_eq ((isCutSystem_iff_forall hV hd hc κ).1 hκ p)
    ((isFillingSystem_iff_forall hV hd hc (X.collarStrip b) A).1 ((isFilling_iff b).1 hA) p)
    (preimage_arcClasses hV hd hc κ p ▸ preimage_mono hκA) ha (by
      rwa [← preimage_constantArcs hV hd hc, ← preimage_arcClasses hV hd hc,
        ← preimage_arcClasses hV hd hc, ← preimage_union, ← preimage_union])
  refine ⟨d.map (isLocalDiffeomorph_subtype_val (V p)) Subtype.val_injective, fun i => ?_, rfl⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
  have hi : range (κ i).toFun ⊆ V p := (κ i).range_subset (hV p) (z := middlePoint s) (by
    show (κ i).arc.1 s ∈ _
    exact hs ▸ (d.arc.1 t).2)
  exact disjoint_left.1 (hdi ⟨i, hi⟩) ⟨t, rfl⟩ ⟨s, Subtype.ext hs⟩

/-- **A cut system whose arcs belong to a filling system** can be extended to a cut system of this
filling system. -/
theorem IsFilling.exists_isCutSystem_sum (hA : X.IsFilling A) (hκ : IsCutSystem κ)
    (hκA : arcClasses κ ⊆ A) (b : ExtendedSimplex n) :
    ∃ (m : ℕ) (l : Fin m → Strip X.carrier), IsCutSystem (Sum.elim κ l) ∧
      A = constantArcs ((𝓡∂ 2).boundary X.carrier) ∪ arcClasses (X.collarStrip b) ∪
        arcClasses (Sum.elim κ l) := by
  obtain ⟨n₀, κ₀, -, hA₀⟩ := hA b
  set B := constantArcs ((𝓡∂ 2).boundary X.carrier) ∪ arcClasses (X.collarStrip b) with hBdef
  have hB : B ⊆ A := hA₀ ▸ subset_union_left
  have hrev : ∀ a ∈ A, a.reverse ∈ A := by
    subst hA₀
    rintro a ((⟨x, rfl⟩ | ha) | ha)
    exacts [.inl (.inl ⟨x, rfl⟩), .inl (.inr (reverse_mem_arcClasses ha)),
      .inr (reverse_mem_arcClasses ha)]
  have hfin : (A \ B).Finite := (finite_iUnion fun i => toFinite
    ({.mk (κ₀ i).arc, .reverse (.mk (κ₀ i).arc)} : Set (ArcClass _))).subset fun a ha =>
      (hA₀.le ha.1).resolve_left ha.2
  suffices key : ∀ (ι' : Type) [Finite ι'] (l : ι' → Strip X.carrier), IsCutSystem (Sum.elim κ l) →
      arcClasses (Sum.elim κ l) ⊆ A → ∃ (ι' : Type) (_ : Finite ι') (l : ι' → Strip X.carrier),
        IsCutSystem (Sum.elim κ l) ∧ A = B ∪ arcClasses (Sum.elim κ l) by
    obtain ⟨ι', _, l, hl, hAl⟩ := key Empty Empty.elim (by
      convert! hκ.comp_equiv (Equiv.sumEmpty ι Empty)
      exact funext (Sum.rec (fun _ => rfl) isEmptyElim)) (by
      rw [arcClasses_sum]
      exact union_subset hκA (iUnion_subset isEmptyElim))
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι'
    have h1 : Sum.elim κ (l ∘ e.symm) = Sum.elim κ l ∘ Equiv.sumCongr (.refl ι) e.symm :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    refine ⟨m, l ∘ e.symm, h1 ▸ hl.comp_equiv _, hAl.trans (congrArg (B ∪ ·) ?_)⟩
    rw [h1]
    exact ((Equiv.sumCongr (.refl ι) e.symm).surjective.iUnion_comp _).symm
  intro ι' _ l hl hlA
  induction hN : ((A \ B) \ arcClasses (Sum.elim κ l)).ncard using Nat.strong_induction_on
    generalizing ι' l with
  | _ N ih =>
    subst hN
    by_cases hAl : A ⊆ B ∪ arcClasses (Sum.elim κ l)
    · exact ⟨ι', inferInstance, l, hl, hAl.antisymm (union_subset hB hlA)⟩
    · obtain ⟨a, ha, hal⟩ := not_subset.1 hAl
      obtain ⟨d, hd, rfl⟩ := hA.exists_strip_mk_eq hl hlA b ha hal
      have h1 : arcClasses (Sum.elim κ (Sum.elim l fun _ : Unit => d)) =
          arcClasses (Sum.elim κ l) ∪ {.mk d.arc, .reverse (.mk d.arc)} := by
        rw [arcClasses_sum, arcClasses_sum, arcClasses_sum, union_assoc, arcClasses, arcClasses,
          arcClasses, iUnion_const]
      refine ih _ (ncard_lt_ncard ?_ (hfin.subset sdiff_subset)) (ι' ⊕ Unit)
        (Sum.elim l fun _ => d) ?_ ?_ rfl
      · rw [h1]
        refine ⟨sdiff_subset_sdiff_right subset_union_left, fun h => ?_⟩
        exact (h ⟨⟨ha, fun h => hal (.inl h)⟩, fun h => hal (.inr h)⟩).2 (.inr (.inl rfl))
      · convert! (hl.insert d hd).comp_equiv
          ((Equiv.sumAssoc ι ι' Unit).symm.trans (Equiv.optionEquivSumPUnit _).symm)
        exact funext (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      · exact h1 ▸ union_subset hlA (pair_subset ha (hrev _ ha))

end StatementNotions.OpenModuli.SurfaceFamily
