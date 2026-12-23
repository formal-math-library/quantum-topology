import Canon.Lemmas.Supergeometry.Line.ClosedSpinors
import Canon.Lemmas.Supergeometry.Line.CoreSpinor
import Canon.Lemmas.Supergeometry.Line.DiracOperator
import Canon.Lemmas.Supergeometry.Line.PartOfLine
import Canon.Lemmas.Supergeometry.Line.Transition

/-!
# Harmonic spinors in charts

## Main results

* `Supermanifold.mem_harmonicSpinors_iff`: the harmonic spinors are the parallel ones.
* `Supermanifold.restrict_mem_span`: on connected open parts of a chart the harmonic spinors are the
  multiples of the odd coordinate.
* `Supermanifold.finiteDimensional_harmonicSpinors`: on a compact manifold they have finite
  dimension.
* `Supermanifold.isDirac_timesOdd_iff`: on open parts of the line the Dirac operator takes the
  spinor `f θ` to the derivative of `f`.
* `Supermanifold.timesOdd_mem_harmonicSpinors_iff`: there it is harmonic exactly if the derivative
  of `f` is zero.
-/

open TopologicalSpace Set Topology Module

noncomputable section

universe u

namespace Supermanifold

/-- The harmonic spinors are the parallel ones: near each point of a chart they are a number times
the odd coordinate. -/
theorem mem_harmonicSpinors_iff {S : Supermanifold.{0}} (hS : S.oddDim = 0) {Y : LineFamily S}
    {U : Opens Y.total.space} {a : Y.total.functions U} : a ∈ harmonicSpinors Y U ↔
      ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, x ∈ U → ∃ r, IsMultipleAt a c.coords.odd x r :=
  ⟨fun ha _ hc _ hx hU => exists_isMultipleAt hS ha hc hx hU, mem_harmonicSpinors_of_forall⟩

/-- Whether a function is a multiple of another near a point depends on its germ at the point. -/
theorem isMultipleAt_restrict_iff {M : Supermanifold.{u}} {U U' V : Opens M.space} (h : U' ≤ U)
    {a : M.functions U} {θ : M.functions V} {x : M.space} (hx : x ∈ U') {r : ℝ} :
    IsMultipleAt (M.restrict h a) θ x r ↔ IsMultipleAt a θ x r := by
  constructor
  · rintro ⟨W, hW, hW', hxW, e⟩
    exact ⟨W, hW.trans h, hW', hxW, (M.restrict_restrict _ _ _).symm.trans e⟩
  · rintro ⟨W, hW, hW', hxW, e⟩
    refine ⟨W ⊓ U', inf_le_right, inf_le_left.trans hW', ⟨hxW, hx⟩, ?_⟩
    have e' := congrArg (M.restrict (inf_le_left : W ⊓ U' ≤ W)) e
    rwa [map_smul, M.restrict_restrict, M.restrict_restrict,
      ← M.restrict_restrict inf_le_right h] at e'

section

variable {S : Supermanifold.{0}} {Y : LineFamily S} (hS : S.oddDim = 0)

include hS

/-- The harmonic spinors on two disjoint open sets are pairs of harmonic spinors. -/
theorem finrank_harmonicSpinors_sup {A B : Opens Y.total.space} (hAB : Disjoint A B)
    [FiniteDimensional ℝ (harmonicSpinors Y A)] [FiniteDimensional ℝ (harmonicSpinors Y B)] :
    finrank ℝ (harmonicSpinors Y (A ⊔ B)) =
      finrank ℝ (harmonicSpinors Y A) + finrank ℝ (harmonicSpinors Y B) := by
  have hr {U U' : Opens Y.total.space} (h : U' ≤ U) {a} (ha : a ∈ harmonicSpinors Y U) :
      Y.total.restrict h a ∈ harmonicSpinors Y U' := mem_harmonicSpinors_of_forall
    fun c hc x hx hU => (exists_isMultipleAt hS ha hc hx (h hU)).imp fun _ =>
      (isMultipleAt_restrict_iff h hU).2
  let f : harmonicSpinors Y (A ⊔ B) →ₗ[ℝ] harmonicSpinors Y A × harmonicSpinors Y B :=
    ((Y.total.restrict le_sup_left).toLinearMap.restrict fun _ => hr _).prod
      ((Y.total.restrict le_sup_right).toLinearMap.restrict fun _ => hr _)
  rw [← finrank_prod]
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun a ha => ?_, ?_⟩).finrank_eq
  · refine Subtype.ext (eq_of_locally_eq fun x hx => ?_)
    obtain hx | hx := hx
    · exact ⟨A, le_sup_left, hx, (congrArg (fun z => z.1.1) ha).trans (map_zero _).symm⟩
    · exact ⟨B, le_sup_right, hx, (congrArg (fun z => z.2.1) ha).trans (map_zero _).symm⟩
  · rintro ⟨a, b⟩
    have hs := Y.total.subsingleton_functions (U := A ⊓ B) fun x hx => hAB.le_bot hx
    have hs' := Y.total.subsingleton_functions (U := B ⊓ A) fun x hx => hAB.le_bot hx.symm
    obtain ⟨c, hc, -⟩ := existsUnique_glue (M := Y.total) (U := A ⊔ B)
      (W := fun i : Bool => cond i A B) (Bool.rec le_sup_right le_sup_left)
      (fun x hx => hx.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) (Bool.rec b.1 a.1) (by
        rintro (_ | _) (_ | _)
        exacts [rfl, hs'.elim _ _, hs.elim _ _, rfl])
    refine ⟨⟨c, mem_harmonicSpinors_of_forall fun d hd x hx hx' => ?_⟩,
      Prod.ext (Subtype.ext (hc true)) (Subtype.ext (hc false))⟩
    obtain hx' | hx' := hx'
    · exact (exists_isMultipleAt hS a.2 hd hx hx').imp fun r h =>
        (isMultipleAt_restrict_iff le_sup_left hx').1 ((hc true).symm ▸ h)
    · exact (exists_isMultipleAt hS b.2 hd hx hx').imp fun r h =>
        (isMultipleAt_restrict_iff le_sup_right hx').1 ((hc false).symm ▸ h)

/-- On a connected open part of a chart the harmonic spinors are multiples of the odd coordinate. -/
theorem restrict_mem_span {U : Opens Y.total.space} {a : Y.total.functions U}
    (ha : a ∈ harmonicSpinors Y U) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {D : Opens Y.total.space} (h : D ≤ U) (h' : D ≤ c.domain)
    (hD : IsPreconnected (D : Set Y.total.space)) :
    Y.total.restrict h a ∈ Submodule.span ℝ {Y.total.restrict h' c.coords.odd} := by
  obtain hne | ⟨y, hy⟩ := (D : Set Y.total.space).eq_empty_or_nonempty
  · have := Y.total.subsingleton_functions (U := D) fun y hy => hne.subset hy
    exact (Subsingleton.elim 0 (Y.total.restrict h a)) ▸ zero_mem _
  choose! r hr using fun z (hz : z ∈ D) => exists_isMultipleAt hS ha hc (h' hz) (h hz)
  have hry (z) (hz : z ∈ D) : r z = r y := by
    refine hD.induction₂' (fun z w => r z = r w) (fun z hz => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) hz hy
    obtain ⟨W, hW, hW', hzW, e⟩ := hr z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (W.2.mem_nhds hzW)]
      with w hw hwW
    have := (Y.isOpenEmbedding c hc).eq_of_isMultipleAt ⟨W, hW, hW', hwW, e⟩ (hr w hw)
    exact ⟨this, this.symm⟩
  refine Submodule.mem_span_singleton.2 ⟨r y, (eq_of_locally_eq fun z hz => ?_).symm⟩
  obtain ⟨W, hW, hW', hzW, e⟩ := hr z hz
  have e' := congrArg (Y.total.restrict (inf_le_left : W ⊓ D ≤ W)) e
  rw [map_smul, Y.total.restrict_restrict, Y.total.restrict_restrict, hry z hz] at e'
  exact ⟨W ⊓ D, inf_le_right, ⟨hzW, hz⟩, by
    rw [map_smul, Y.total.restrict_restrict, Y.total.restrict_restrict, e']⟩

variable [Subsingleton S.space]

/-- Harmonic spinors on a manifold over the point that are determined by their values near a compact
set have finite dimension. -/
theorem finiteDimensional_of_isCompact {P : Submodule ℝ (Y.total.functions ⊤)}
    (hP : P ≤ harmonicSpinors Y ⊤) {K : Set Y.total.space} (hK : IsCompact K)
    (h : ∀ a ∈ P, (∀ y ∈ K, ∃ W : Opens Y.total.space, y ∈ W ∧
      Y.total.restrict (le_top : W ≤ ⊤) a = 0) → a = 0) : FiniteDimensional ℝ P := by
  choose c hc hyc using Y.exists_chart
  choose D hyD hD _ hD' using fun y => (Y.isOpenEmbedding _ (hc y)).exists_box (hyc y)
    Filter.univ_mem
  have hconn (y) : IsPreconnected (D y : Set Y.total.space) := by
    convert hD' y (Y.proj y) using 1
    exact Set.ext fun z => ⟨fun h => ⟨h, Subsingleton.elim _ _⟩, And.left⟩
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => D y) fun y _ => (D y).2.mem_nhds (hyD y)
  let f : P →ₗ[ℝ] ∀ y : t, Submodule.span ℝ {Y.total.restrict (hD y) (c y).coords.odd} :=
    LinearMap.pi fun y => LinearMap.codRestrict _
      ((Y.total.restrict (le_top : D y ≤ ⊤)).toLinearMap.comp P.subtype)
        fun a => restrict_mem_span hS (hP a.2) (hc y) le_top (hD y) (hconn y)
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).2 fun a ha =>
    Subtype.ext (h a.1 a.2 fun y hy => ?_))
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨D z, hyz, congrArg Subtype.val (congrFun ha ⟨z, hz⟩)⟩

/-- On a compact manifold over the point the harmonic spinors have finite dimension. -/
theorem finiteDimensional_harmonicSpinors [CompactSpace Y.total.space] :
    FiniteDimensional ℝ (harmonicSpinors Y ⊤) :=
  finiteDimensional_of_isCompact hS le_rfl isCompact_univ fun _ _ h => eq_of_locally_eq fun y _ =>
    let ⟨W, hy, e⟩ := h y trivial
    ⟨W, le_top, hy, e.trans (map_zero _).symm⟩

/-- On the closed components of a bordism over the point the harmonic spinors have finite
dimension. -/
theorem LineBordism.finiteDimensional_closedSpinors {Y₀ Y₁ : LineObject S}
    (B : LineBordism Y₀ Y₁) : FiniteDimensional ℝ B.closedSpinors := by
  have hK : IsCompact B.core := isCompact_iff_isCompact_univ.2
    (B.isProperMap_core.isCompact_preimage (K := univ) finite_univ.isCompact)
  refine finiteDimensional_of_isCompact hS (fun _ h => h.1) hK fun a ha h => eq_of_locally_eq
    fun y _ => ?_
  by_cases hy : y ∈ B.core
  · obtain ⟨W, hW, e⟩ := h y hy
    exact ⟨W, le_top, hW, e.trans (map_zero _).symm⟩
  · exact ⟨⟨B.coreᶜ, hK.isClosed.isOpen_compl⟩, le_top, hy,
      (ha.2 _ disjoint_compl_left).trans (map_zero _).symm⟩

end

variable {V : Opens (EuclideanSpace ℝ (Fin 1))}

/-- The coefficient of the spinor `f θ` is the function `f`. -/
theorem hasCoefficientAt_timesOdd_iff {U : Opens V} {f : smoothFunctions (openImage U)} {F : ℝ → ℝ}
    {x : V} (hx : x ∈ U) : (domainChart 0 V).HasCoefficientAt (timesOdd (W := V) f) F x ↔
      ∀ᶠ y in 𝓝 x.1, extendByZero f.1 y = F (y 0) := by
  constructor
  · rintro ⟨W, h, h', g, hxW, e, he⟩
    filter_upwards [(openImage W).2.mem_nhds ⟨x, hxW, rfl⟩]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, s, hg⟩ := exists_eq_add_smul_ι (g.1 ⟨z.1, z, hz, rfl⟩)
    have e₁ := congrArg (fun a => ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) a 0)
      (congrFun (congrArg Subtype.val e) ⟨z.1, z, hz, rfl⟩)
    change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) (algebraMap ℝ _ (f.1 _) *
      ExteriorAlgebra.ι ℝ _) 0 = ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ)
        (g.1 ⟨z.1, z, hz, rfl⟩ * ExteriorAlgebra.ι ℝ (Pi.single 0 1)) 0 at e₁
    have e₂ := (evalAt_superDomain (⟨z, hz⟩ : W) g).symm.trans ((he ⟨z, hz⟩).trans
      (congrArg F (evalAt_evenCoordinate (V := ⊤) ⟨z, trivial⟩ _)))
    rw [hg, map_add, AlgHom.commutes, map_smul] at e₂
    rw [hg, add_mul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero,
      ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
      ExteriorAlgebra.ι_leftInverse] at e₁
    refine (extendByZero_apply f.1 ⟨z.1, z, h hz, rfl⟩).trans (Eq.trans ?_ e₂)
    simpa [ExteriorAlgebra.algebraMapInv] using e₁
  · intro e
    obtain ⟨O, hO, hO', hxO⟩ := eventually_nhds_iff.1 e
    let W : Opens V := U ⊓ ⟨Subtype.val ⁻¹' O, hO'.preimage continuous_subtype_val⟩
    refine ⟨W, inf_le_left, le_top, (superDomain 1 1 V).restrict (inf_le_left : W ≤ U)
      (ofSmooth 1 f), ⟨hx, hxO⟩, map_mul _ _ _, fun y => ?_⟩
    refine ((superDomain 1 1 V).evalAt_restrict _ _ _).trans ((evalAt_superDomain _ _).trans
      ((AlgHom.commutes ExteriorAlgebra.algebraMapInv _).trans ?_))
    exact (extendByZero_apply f.1 ⟨y.1.1, y.1, y.2.1, rfl⟩).symm.trans ((hO _ y.2.2).trans
      (congrArg F (evalAt_evenCoordinate (V := ⊤) ⟨y.1, trivial⟩ _)).symm)

/-- The Dirac operator takes the spinor `f θ` to the derivative of `f`. -/
theorem isDirac_timesOdd_iff {U : Opens V} {f g : smoothFunctions (openImage U)} :
    (partOfLine V).IsDirac (U := U) (timesOdd (W := V) f) (timesOdd (W := V) g) ↔
      partialDeriv 0 f = g := by
  constructor
  · refine fun h => Subtype.ext (funext fun ⟨_, x, hx, rfl⟩ => ?_)
    obtain ⟨F, G, hf, hg, h⟩ := h _ rfl x trivial hx
    have hx' := evalAt_evenCoordinate (q := 1) (V := (⊤ : Opens V)) ⟨x, trivial⟩ (Fin.last 0)
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => F (y 0)) _ x.1 :=
      (hx' ▸ h.self_of_nhds).hasFDerivAt.comp x.1
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hf := (hasCoefficientAt_timesOdd_iff hx).1 hf
    have hg := ((hasCoefficientAt_timesOdd_iff hx).1 hg).self_of_nhds
    change fderiv ℝ (extendByZero f.1) x.1 _ = _
    rw [(hd.congr_of_eventuallyEq hf).fderiv, ← extendByZero_apply g.1, hg]
    simp
  · rintro rfl _ rfl x - hx
    have hv (y : EuclideanSpace ℝ (Fin 1)) : y = y 0 • EuclideanSpace.single 0 1 := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    let l (t : ℝ) : EuclideanSpace ℝ (Fin 1) := t • EuclideanSpace.single 0 1
    refine ⟨fun t => extendByZero f.1 (l t), fun t => extendByZero (partialDeriv 0 f).1 (l t),
      (hasCoefficientAt_timesOdd_iff hx).2 (.of_forall fun y => congrArg _ (hv y)),
      (hasCoefficientAt_timesOdd_iff hx).2 (.of_forall fun y => congrArg _ (hv y)), ?_⟩
    have hx' := evalAt_evenCoordinate (q := 1) (V := (⊤ : Opens V)) ⟨x, trivial⟩ (Fin.last 0)
    have hl : Continuous l := by fun_prop
    have hU := hl.continuousAt (x := x.1 0) |>.preimage_mem_nhds
      ((openImage U).2.mem_nhds ⟨x, hx, hv x.1⟩)
    refine hx' ▸ ?_
    filter_upwards [hU] with t ht
    have := (differentiableAt_extendByZero f ⟨l t, ht⟩).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    rw [one_smul] at this
    exact (extendByZero_apply (partialDeriv 0 f).1 ⟨l t, ht⟩) ▸ this

/-- The spinor `f θ` is harmonic exactly if the derivative of `f` is zero. -/
theorem timesOdd_mem_harmonicSpinors_iff {U : Opens V} (f : smoothFunctions (openImage U)) :
    timesOdd (W := V) f ∈ harmonicSpinors (partOfLine V) U ↔ partialDeriv 0 f = 0 := by
  rw [← isDirac_timesOdd_iff, map_zero]
  exact and_iff_right (parity_timesOdd f)

/-- The odd coordinate is a harmonic spinor. -/
theorem oddCoordinate_mem_harmonicSpinors (U : Opens V) :
    oddCoordinate (V := U) 0 ∈ harmonicSpinors (partOfLine V) U := by
  refine mem_harmonicSpinors_of_forall ?_
  rintro _ rfl x - hx
  exact ⟨1, U, le_rfl, le_top, hx, (one_smul ℝ (oddCoordinate (V := U) 0)).symm⟩

/-- On a connected open set the harmonic spinors are the multiples of the odd coordinate. -/
theorem harmonicSpinors_eq_span {U : Opens V} (hU : IsPreconnected (U : Set V)) :
    harmonicSpinors (partOfLine V) U = Submodule.span ℝ {oddCoordinate (V := U) 0} := by
  refine le_antisymm (fun a ha => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (oddCoordinate_mem_harmonicSpinors U))
  exact (congrArg (· ∈ Submodule.span ℝ {oddCoordinate (V := U) 0})
    ((partOfLine V).total.restrict_refl U a)).mp
      (restrict_mem_span rfl ha (c := domainChart 0 V) rfl le_rfl le_top hU)

/-- On an interval the harmonic spinors have dimension one. -/
theorem finrank_harmonicSpinors_of_isConnected {U : Opens V} (hU : IsConnected (U : Set V)) :
    finrank ℝ (harmonicSpinors (partOfLine V) U) = 1 := by
  obtain ⟨y, hy⟩ := hU.nonempty
  rw [harmonicSpinors_eq_span hU.isPreconnected]
  exact finrank_span_singleton ((isOpenEmbedding_domainChart (q := 0) (W := ⊤)
    fun _ _ => trivial).restrict_odd_ne_zero (W := U) le_top hy)

end Supermanifold

end
