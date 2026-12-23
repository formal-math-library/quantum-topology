import Canon.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry

/-!
# Configurations of points as framed tangles

Two facts relate the framed tangles to configurations of points.

* For a finite set `A` of points of `ℝ^r × (-1, 1)^e`, the parallel sheets `A × ℝ^n`, cut down to
  the box of the standard intervals, are the manifold of a constant family of framed tangles
  (`HigherTangle.TangSimplex.sheets`); for `A` a single point at the origin this is the framed
  point, and for `n = 0` it is the configuration `A` itself.
* Conversely a framed tangle of dimension zero is a finite set of points in each fibre
  (`HigherTangle.TangSimplex.finite_fibre`), and it has only one framing
  (`HigherTangle.TangSimplex.eq_of_toPBordSimplex_eq`).
-/

open scoped Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point at which a set has a local equation with as many components as the dimension of the
space is isolated in the set. -/
theorem IsLocalEquation.eventually_notMem [FiniteDimensional ℝ E] {M : Set E} {x : E} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquation M x F) (hc : Module.finrank ℝ E = c) :
    ∀ᶠ z in 𝓝[≠] x, z ∉ M := by
  obtain ⟨hsm, hsurj, U, hU, hxU, hMU⟩ := hF
  have hd : HasFDerivAt F (fderiv ℝ F x) x :=
    (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hc])).2 hsurj
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot.2 hinj)
  have hne : ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := hd.eventually_ne ⟨K, hK⟩
  have hU' : ∀ᶠ z in 𝓝[≠] x, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hxU)
  filter_upwards [hne, hU'] with z hz hzU hzM
  have : z ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hzM, hzU⟩
  exact hz this.1

/-- A compact set with a local equation, at each of its points, with as many components as the
dimension of the space is finite: a compact submanifold of dimension zero is a finite set. -/
theorem finite_of_isCompact_of_isLocalEquation [FiniteDimensional ℝ E] {M : Set E} {c : ℕ}
    (hM : IsCompact M) (hc : Module.finrank ℝ E = c)
    (h : ∀ x ∈ M, ∃ F : E → Fin c → ℝ, IsLocalEquation M x F) : M.Finite := by
  refine hM.finite (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  obtain ⟨F, hF⟩ := h x hx
  exact Filter.inf_principal_eq_bot.2 (hF.eventually_notMem hc)

end HigherBord

namespace HigherTangle

open HigherBord

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-! ### Parallel sheets over a finite set of points -/

/-- The manifold of the parallel sheets over a set `A` of points of `ℝ^r × ℝ^e`, with intervals
`I`: the points of `ℝ^r × ℝ^(e+n) × |Δ^l|_e` whose `ℝ^r`-component and first `e` box coordinates
form a point of `A` and whose box coordinates lie in the boxes spanned by `I`. -/
def sheetSet (A : Set ((Fin r → ℝ) × (Fin e → ℝ))) (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    Set (Total r (e + n) l) :=
  {x | (x.1, fun b => x.2.1 (Fin.castAdd n b)) ∈ A ∧ x.2 ∈ boxFamily I}

variable {A : Set ((Fin r → ℝ) × (Fin e → ℝ))}

/-- For a finite set `A`, the `ℝ^r`-components of the points of `sheetSet A I` form a bounded
set. -/
theorem sheetSet_isBounded (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    Bornology.IsBounded (Prod.fst '' sheetSet A I) :=
  (hA.image Prod.fst).isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx.1, rfl⟩)

/-- The map sending a point of the total space to its `ℝ^r`-component and its first `e` box
coordinates is continuous. -/
theorem continuous_sheetCoord :
    Continuous fun x : Total r (e + n) l => (x.1, fun b : Fin e => x.2.1 (Fin.castAdd n b)) :=
  continuous_fst.prodMk (continuous_pi fun _ =>
    (continuous_apply _).comp (continuous_fst.comp continuous_snd))

/-- For a finite set `A`, the set of the points of the total space whose `ℝ^r`-component and first
`e` box coordinates form a point of `A` is closed. -/
theorem isClosed_sheetPlane (hA : A.Finite) :
    IsClosed {x : Total r (e + n) l | (x.1, fun b => x.2.1 (Fin.castAdd n b)) ∈ A} :=
  hA.isClosed.preimage continuous_sheetCoord

/-- For a finite set `A`, `sheetSet A I` is closed in the part of the total space over the boxes
spanned by `I`. -/
theorem sheetSet_isClosed (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∀ x ∈ closure (sheetSet A I), x.2 ∈ boxFamily I → x ∈ sheetSet A I := by
  intro x hx hbox
  have hsub : sheetSet A I ⊆
      {x : Total r (e + n) l | (x.1, fun b => x.2.1 (Fin.castAdd n b)) ∈ A} :=
    fun y hy => hy.1
  exact ⟨closure_minimal hsub (isClosed_sheetPlane hA) hx, hbox⟩

/-- For a finite set `A`, `sheetSet A I` is proper over the boxes spanned by `I`: its part over a
compact set of box points is compact. -/
theorem sheetSet_proper (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∀ K : Set ((Fin (e + n) → ℝ) × ExtSimplex l), K ⊆ boxFamily I → IsCompact K →
      IsCompact (sheetSet A I ∩ Prod.snd ⁻¹' K) := by
  intro K hK hKc
  have h : sheetSet A I ∩ Prod.snd ⁻¹' K = ((Prod.fst '' A) ×ˢ K) ∩
      {x : Total r (e + n) l | (x.1, fun b => x.2.1 (Fin.castAdd n b)) ∈ A} := by
    ext x
    constructor
    · rintro ⟨⟨h1, -⟩, h4⟩
      exact ⟨⟨⟨_, h1, rfl⟩, h4⟩, h1⟩
    · rintro ⟨⟨-, h4⟩, h1⟩
      exact ⟨⟨h1, hK h4⟩, h4⟩
  rw [h]
  exact ((hA.image Prod.fst).isCompact.prod hKc).inter_right (isClosed_sheetPlane hA)

/-- Near each of its points the manifold of the parallel sheets is a fibre of the linear map
`ambientPointMap`. -/
theorem exists_isOpen_sheetSet (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (x : Total r (e + n) l) (hx : x ∈ sheetSet A I) :
    ∃ W : Set (Ambient r (e + n) l), IsOpen W ∧ x.toAmbient ∈ W ∧
      Total.toAmbient '' sheetSet A I ∩ W =
        {z | ambientPointMap r e n l z = (x.1, fun b => x.2.1 (Fin.castAdd n b), 1)} ∩ W := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r I
  have hc : Continuous fun z : Ambient r (e + n) l =>
      (z.1, fun b : Fin e => z.2.1 (Fin.castAdd n b)) :=
    continuous_fst.prodMk (continuous_pi fun _ =>
      (continuous_apply _).comp (continuous_fst.comp continuous_snd))
  have hV : IsOpen {z : Ambient r (e + n) l | (z.1, fun b : Fin e => z.2.1 (Fin.castAdd n b)) ∈
      (A \ {(x.1, fun b => x.2.1 (Fin.castAdd n b))})ᶜ} :=
    (hA.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage hc
  refine ⟨W ∩ _, hW.inter hV, ⟨(hWI x).2 hx.2, fun h => h.2 rfl⟩, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hzW, hzV⟩
    refine ⟨?_, hzW, hzV⟩
    have hy1 : (y.1, fun b => y.2.1 (Fin.castAdd n b)) =
        (x.1, fun b => x.2.1 (Fin.castAdd n b)) := by
      by_contra hne
      exact hzV ⟨hy.1, hne⟩
    have ha : y.1 = x.1 := (Prod.mk.inj hy1).1
    have hb : (fun b => y.2.1 (Fin.castAdd n b)) = fun b => x.2.1 (Fin.castAdd n b) :=
      (Prod.mk.inj hy1).2
    change ambientPointMap r e n l y.toAmbient = _
    rw [ambientPointMap_apply]
    exact Prod.ext ha (Prod.ext hb y.2.2.2)
  · rintro ⟨hz, hzW, hzV⟩
    change ambientPointMap r e n l z = _ at hz
    rw [ambientPointMap_apply] at hz
    have h1 : z.1 = x.1 := congrArg Prod.fst hz
    have h2 : (fun b => z.2.1 (Fin.castAdd n b)) = fun b => x.2.1 (Fin.castAdd n b) :=
      congrArg (fun q => q.2.1) hz
    have h3 : ∑ j, z.2.2 j = 1 := congrArg (fun q => q.2.2) hz
    have hxz : Total.toAmbient (r := r) (z.1, z.2.1, ⟨z.2.2, h3⟩) = z := rfl
    refine ⟨⟨(z.1, z.2.1, ⟨z.2.2, h3⟩), ⟨?_, (hWI (z.1, z.2.1, ⟨z.2.2, h3⟩)).1 hzW⟩, hxz⟩,
      hzW, hzV⟩
    change (z.1, fun b => z.2.1 (Fin.castAdd n b)) ∈ A
    rw [h1, h2]
    exact hx.1

/-- For a finite set `A`, the projection of `sheetSet A I` to the simplex is submersive at each of
its points. -/
theorem sheetSet_submersion (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∀ x ∈ sheetSet A I, IsSubmersiveOnAt (n + l) (Total.toAmbient '' sheetSet A I)
      (simplexProj r (e + n) l) (simplexDirection l) x.toAmbient := by
  intro x hx
  obtain ⟨W, hW, hxW, hMW⟩ := exists_isOpen_sheetSet hA I x hx
  refine isSubmersiveOnAt_of_linear (finrank_pointTarget r e)
    (by rw [finrank_ambient]; omega) (ambientPointMap r e n l) ambientPointMap_surjective
    _ hW hMW hxW _ _ ⟨x, hx, rfl⟩ (fun v hv => ?_) ?_
  · rw [ambientPointMap_apply] at hv
    exact (mem_simplexDirection _).2 (congrArg (fun t => t.2.2) hv)
  intro h hh
  rw [mem_simplexDirection] at hh
  refine ⟨(0, 0, h), ?_, rfl⟩
  rw [ambientPointMap_apply]
  exact Prod.ext rfl (Prod.ext rfl hh)

/-- If no interval in the first `e` directions contains the corresponding coordinate of a point of
the finite set `A`, the cut projection in any direction `i` is submersive on `sheetSet A I` at each
point whose `i`-th box coordinate lies in an interval of `I i`. -/
theorem sheetSet_cut_submersive (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (hI : ∀ p ∈ A, ∀ (b : Fin e) (j : Fin (k (Fin.castAdd n b) + 1)) (s : ExtSimplex l),
      ¬ ((I (Fin.castAdd n b)).a j s ≤ p.2 b ∧ p.2 b ≤ (I (Fin.castAdd n b)).b j s)) :
    ∀ i j, ∀ x ∈ sheetSet A I, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' sheetSet A I) (cutProj r (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  intro i j x hx h1 h2
  have hie : e ≤ (i : ℕ) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨b, rfl⟩ : ∃ b : Fin e, Fin.castAdd n b = i := ⟨⟨i, hlt⟩, Fin.ext rfl⟩
    exact hI _ hx.1 b j x.2.2 ⟨h1, h2⟩
  obtain ⟨W, hW, hxW, hMW⟩ := exists_isOpen_sheetSet hA I x hx
  refine isSubmersiveOnAt_of_linear (finrank_pointTarget r e)
    (by rw [finrank_ambient]; omega) (ambientPointMap r e n l) ambientPointMap_surjective
    _ hW hMW hxW _ _ ⟨x, hx, rfl⟩ (fun v hv => ?_) ?_
  · rw [ambientPointMap_apply] at hv
    exact ⟨trivial, (mem_simplexDirection _).2 (congrArg (fun t => t.2.2) hv)⟩
  rintro ⟨u, h⟩ huh
  have hh : ∑ j, h j = 0 := (mem_simplexDirection h).1 (Submodule.mem_prod.1 huh).2
  refine ⟨(0, fun j' => if h' : i ≤ j' then u ⟨j', h'⟩ else 0, h), ?_, ?_⟩
  · rw [ambientPointMap_apply]
    refine Prod.ext rfl (Prod.ext (funext fun b => ?_) hh)
    have hb : ¬ i ≤ Fin.castAdd n b := by
      rw [Fin.le_def, Fin.val_castAdd]
      have := b.2
      omega
    simp [hb]
  · refine Prod.ext (funext fun j' => ?_) rfl
    simp [cutProj, j'.2]

/-- Near each of its points a fibre of the parallel sheets is a fibre of the linear map
`fibrePointMap`. -/
theorem exists_isOpen_fibre_sheetSet (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (sheetSet A I) s) :
    ∃ U : Set (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))), IsOpen U ∧ v ∈ U ∧
      fibre (sheetSet A I) s ∩ U = {w | fibrePointMap r e n w = fibrePointMap r e n v} ∩ U := by
  have hV : IsOpen {w : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) |
      fibrePointMap r e n w ∈ (A \ {fibrePointMap r e n v})ᶜ} :=
    (hA.subset Set.sdiff_subset).isClosed.isOpen_compl.preimage (fibrePointMap r e n).continuous
  refine ⟨_, (isOpen_setOf_mem_boxFamily r I s).inter hV, ⟨hv.2, fun h => h.2 rfl⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨⟨h1, -⟩, h4, h5⟩
    refine ⟨?_, h4, h5⟩
    by_contra hne
    exact h5 ⟨h1, hne⟩
  · rintro ⟨h, h4, h5⟩
    change fibrePointMap r e n w = fibrePointMap r e n v at h
    refine ⟨⟨?_, h4⟩, h4, h5⟩
    change fibrePointMap r e n w ∈ A
    rw [h]
    exact hv.1

/-- For a finite set `A`, each fibre of `sheetSet A I` has, at each of its points, a local equation
with `r + e` components. -/
theorem exists_isLocalEquation_fibre_sheetSet (hA : A.Finite)
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre (sheetSet A I) s) :
    ∃ F : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) → Fin (r + e) → ℝ,
      IsLocalEquation (fibre (sheetSet A I) s) v F := by
  obtain ⟨U, hU, hvU, hMU⟩ := exists_isOpen_fibre_sheetSet hA I s v hv
  obtain ⟨F, hF, -⟩ := exists_isLocalEquation_of_linear (c := r + e)
    (by simp [Module.finrank_prod]) (fibrePointMap r e n) fibrePointMap_surjective _ hU hMU hvU
  exact ⟨F, hF⟩

/-- For a finite set `A`, the tangent space of a fibre of `sheetSet A I`, at each of its points,
is the coordinate plane `fibrePointKer r e n`. -/
theorem tangentSpace_fibre_sheetSet (hA : A.Finite) (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (sheetSet A I) s) :
    tangentSpace (fibre (sheetSet A I) s) v = fibrePointKer r e n := by
  obtain ⟨U, hU, hvU, hMU⟩ := exists_isOpen_fibre_sheetSet hA I s v hv
  exact tangentSpace_eq_ker_of_linear (fibrePointMap r e n) fibrePointMap_surjective _ hU hMU
    hvU hv

/-- No standard interval contains a number of absolute value less than one. -/
theorem not_mem_standardIntervals {k l : ℕ} (j : Fin (k + 1)) (s : ExtSimplex l) {c : ℝ}
    (hc : |c| < 1) : ¬ ((standardIntervals k l).a j s ≤ c ∧ c ≤ (standardIntervals k l).b j s) := by
  rintro ⟨h1, h2⟩
  rw [abs_lt] at hc
  simp only [standardIntervals] at h1 h2
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero] at h1 h2
    linarith
  · have h3 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h0
    linarith

/-- The constant family of parallel sheets over a finite set `A` of points of `ℝ^r × (-1, 1)^e`,
at the level `k`, over the extended `l`-simplex: the intervals are the standard intervals in every
box direction, the manifold is the part of `A × ℝ^n` in the box that they span, in every fibre,
and the framing is the constant homotopy at the base plane. -/
noncomputable def TangSimplex.sheets (A : Set ((Fin r → ℝ) × (Fin e → ℝ))) (hA : A.Finite)
    (hA1 : ∀ p ∈ A, ∀ b, |p.2 b| < 1) (n : ℕ) (k : Fin (e + n) → ℕ) (l : ℕ) :
    TangSimplex r e n k l where
  I _ := standardIntervals _ l
  M := sheetSet A fun _ => standardIntervals _ l
  subset_box _ hx := hx.2
  isBounded := sheetSet_isBounded hA _
  isClosed := sheetSet_isClosed hA _
  proper := sheetSet_proper hA _
  submersion := sheetSet_submersion hA _
  cut_submersive := sheetSet_cut_submersive hA _ fun p hp b j s =>
    not_mem_standardIntervals j s (hA1 p hp b)
  framing s :=
    Framing.ofEuclidean
      (isSubmanifold := exists_isLocalEquation_fibre_sheetSet hA _ s)
      (toFun := fun _ _ => basePoint r e n)
      (continuous_toFun := continuous_const)
      (map_zero := fun x => (Submodule.range_starProjection _).trans
        ((congrArg Submodule.orthogonal (tangentSpace_fibre_sheetSet hA _ s x.1 x.2)).trans
          orthogonal_ker_fibrePointMap).symm)
      (map_one := fun _ => Submodule.range_starProjection _)
  continuous_framing := continuous_const

/-- The points of the fibres of the parallel sheets over `A`: the vectors whose first `r + e`
coordinates form a point of `A` and whose box coordinates lie in the box spanned by the standard
intervals. -/
theorem TangSimplex.mem_fibre_sheets_iff (A : Set ((Fin r → ℝ) × (Fin e → ℝ))) (hA : A.Finite)
    (hA1 : ∀ p ∈ A, ∀ b, |p.2 b| < 1) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    v ∈ fibre (TangSimplex.sheets A hA hA1 n k l).M s ↔
      (fun a => v (Sum.inl a), fun b => v (Sum.inr (Fin.castAdd n b))) ∈ A ∧
        ∀ i : Fin (e + n), -3 < v (Sum.inr i) ∧ v (Sum.inr i) < 4 * (k i : ℝ) - 1 := by
  change ((fun a => v (Sum.inl a), fun b => v (Sum.inr (Fin.castAdd n b))) ∈ A ∧
    ∀ i : Fin (e + n), (standardIntervals (k i) l).a 0 s < v (Sum.inr i) ∧
      v (Sum.inr i) < (standardIntervals (k i) l).b (Fin.last (k i)) s) ↔ _
  simp only [standardIntervals_a_zero, standardIntervals_b_last]

end HigherTangle

namespace HigherTangle

open HigherBord

variable {r e l : ℕ} {k : Fin (e + 0) → ℕ}

/-! ### Tangles of dimension zero -/

/-- The fibres of a simplex of framed tangles of dimension zero are compact: they lie between the
first and the last interval in every box direction. -/
theorem TangSimplex.isCompact_fibre (σ : TangSimplex r e 0 k l) (s : ExtSimplex l) :
    IsCompact (fibre σ.M s) := by
  let K : Set ((Fin (e + 0) → ℝ) × ExtSimplex l) :=
    (Set.univ.pi fun i => Set.Icc ((σ.I i).b 0 s) ((σ.I i).a (Fin.last (k i)) s)) ×ˢ {s}
  have hK : IsCompact K := (isCompact_univ_pi fun i => isCompact_Icc).prod isCompact_singleton
  have hKbox : K ⊆ boxFamily σ.I := by
    rintro ⟨t, s'⟩ ⟨ht, hs⟩ i
    obtain rfl : s' = s := hs
    have hi := ht i (Set.mem_univ i)
    exact ⟨lt_of_lt_of_le ((σ.I i).lt 0 s') hi.1, lt_of_le_of_lt hi.2 ((σ.I i).lt _ s')⟩
  have hc : Continuous fun x : Total r (e + 0) l =>
      (WithLp.toLp 2 (Sum.elim x.1 x.2.1) : EuclideanSpace ℝ (Fin r ⊕ Fin (e + 0))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      cases i with
      | inl a => exact (continuous_apply a).comp continuous_fst
      | inr b => exact (continuous_apply b).comp (continuous_fst.comp continuous_snd))
  have himg : fibre σ.M s = (fun x : Total r (e + 0) l =>
      (WithLp.toLp 2 (Sum.elim x.1 x.2.1) : EuclideanSpace ℝ (Fin r ⊕ Fin (e + 0)))) ''
        (σ.M ∩ Prod.snd ⁻¹' K) := by
    ext v
    constructor
    · intro hv
      refine ⟨(fun i => v (Sum.inl i), fun j => v (Sum.inr j), s), ⟨hv, ⟨fun i _ => ?_, rfl⟩⟩, ?_⟩
      · have hbox := σ.subset_box _ hv i
        have h0 := σ.not_mem_interval i (by have := i.2; omega) 0 hv
        have h1 := σ.not_mem_interval i (by have := i.2; omega) (Fin.last (k i)) hv
        constructor
        · by_contra hlt
          exact h0 ⟨hbox.1.le, (not_le.1 hlt).le⟩
        · by_contra hlt
          exact h1 ⟨(not_le.1 hlt).le, hbox.2.le⟩
      · ext i
        cases i <;> rfl
    · rintro ⟨x, ⟨hx, -, hs⟩, rfl⟩
      obtain ⟨x1, x2, s'⟩ := x
      obtain rfl : s' = s := hs
      exact hx
  rw [himg]
  exact (σ.proper K hKbox hK).image hc

/-- The fibres of a simplex of framed tangles of dimension zero are finite sets of points. -/
theorem TangSimplex.finite_fibre (σ : TangSimplex r e 0 k l) (s : ExtSimplex l) :
    (fibre σ.M s).Finite :=
  finite_of_isCompact_of_isLocalEquation (σ.isCompact_fibre s) (by simp)
    (σ.framing s).exists_isLocalEquation

/-- A simplex of framed tangles of dimension zero is determined by its family of embedded
bordisms: a manifold of dimension zero has only one framing, since the Grassmannian of
all-dimensional planes is a point. -/
theorem TangSimplex.eq_of_toPBordSimplex_eq {σ τ : TangSimplex r e 0 k l}
    (h : σ.toPBordSimplex = τ.toPBordSimplex) : σ = τ := by
  refine TangSimplex.ext_framing h fun s v hv hv' t => Subtype.ext ?_
  have htop : ∀ P : RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + 0))),
      P.1.range = ⊤ := fun P => Submodule.eq_top_of_finrank_eq (P.2.2.trans (by simp))
  exact (ContinuousLinearMap.IsStarProjection.ext_iff ((σ.framing s).toFun ⟨v, hv⟩ t).2.1
    ((τ.framing s).toFun ⟨v, hv'⟩ t).2.1).mpr ((htop _).trans (htop _).symm)

/-- With no box direction, a set of points of `ℝ^r` is the fibre, over every parameter, of a
simplex of framed tangles of dimension zero exactly when it is finite. -/
theorem TangSimplex.exists_fibre_eq_iff_finite {r : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0)))) (k : Fin (0 + 0) → ℕ) (l : ℕ) :
    (∃ σ : TangSimplex r 0 0 k l, ∀ s : ExtSimplex l, fibre σ.M s = F) ↔ F.Finite := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [← hσ (ExtSimplex.vertex 0)]
    exact σ.finite_fibre _
  · intro hF
    have hinj : Function.Injective (fibrePointMap r 0 0) := by
      intro v w h
      rw [fibrePointMap_apply, fibrePointMap_apply] at h
      ext i
      cases i with
      | inl a => exact congrFun (congrArg Prod.fst h) a
      | inr b => exact b.elim0
    refine ⟨TangSimplex.sheets (fibrePointMap r 0 0 '' F) (hF.image _) (fun _ _ b => b.elim0)
      0 k l, fun s => Set.ext fun v => ?_⟩
    rw [TangSimplex.mem_fibre_sheets_iff]
    constructor
    · rintro ⟨⟨w, hw, hwv⟩, -⟩
      exact hinj hwv ▸ hw
    · intro hv
      exact ⟨⟨v, hv, rfl⟩, fun i => i.elim0⟩

/-- With no box direction, a vertex of the space of framed tangles of dimension zero in `ℝ^r` is
determined by its fibre. -/
theorem TangSimplex.eq_of_fibre_eq {r : ℕ} {k : Fin (0 + 0) → ℕ} {σ τ : TangSimplex r 0 0 k 0}
    (h : fibre σ.M (ExtSimplex.vertex 0) = fibre τ.M (ExtSimplex.vertex 0)) : σ = τ := by
  refine TangSimplex.eq_of_toPBordSimplex_eq (PBordSimplex.ext (funext fun i => i.elim0) ?_)
  ext x
  obtain ⟨x1, x2, s⟩ := x
  obtain rfl := ExtSimplex.eq_vertex_zero s
  have hx : ∀ ρ : TangSimplex r 0 0 k 0, (x1, x2, ExtSimplex.vertex 0) ∈ ρ.M ↔
      (WithLp.toLp 2 (Sum.elim x1 x2) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))) ∈
        fibre ρ.M (ExtSimplex.vertex 0) := fun ρ => Iff.rfl
  exact (hx σ).trans ((Set.ext_iff.1 h _).trans (hx τ).symm)

end HigherTangle
