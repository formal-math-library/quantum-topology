/-
Surgery on a Y-graph of the 3-torus whose leaves are not null-homologous creates a colouring.
-/
import Canon.Lemmas.Clasper.TorusY.SurgeryGroup
import Canon.Lemmas.StatementNotions.NullType.Metabelian
import Canon.Lemmas.StatementNotions.NullType.TwistedNull

/-!
# A colouring created by surgery on a Y-graph

The fundamental group of the 3-torus is commutative.  Surgery on the Y-graph whose leaves run round
the three circles of the torus gives a 3-manifold whose fundamental group has a homomorphism to the
permutations of three letters with non-commutative image.  So the leaves must be null-homologous in
`StatementNotions.NullType.isColourable_iff_of_isSurgeryResult`.

## Main results

* `StatementNotions.NullType.isColourable_of_torusY`: the colouring of the result.
* `StatementNotions.NullType.not_isColourable_flatTorus`: the torus has none.
-/

open Set Clasper Clasper.TorusY FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.NullType

/-- The 3-torus has no colouring, its fundamental group being commutative. -/
theorem not_isColourable_flatTorus (G : Type*) [Group G] :
    ¬ IsColourable G (Manifold.FlatTorus 3) := fun ⟨x, φ, g, g', h⟩ =>
  h (by rw [← map_mul, ← map_mul, mul_comm_fundamentalGroup_flatTorus])

variable {ρ : ℂ → ℂ} {c : ℕ} {e : Fin c ≃ Fin 3 × Bool}
  {L : Knot.Link (𝓡 3) (Manifold.FlatTorus 3) c} {T : Knot.Tube L}

/-- **Surgery on the Y-graph of the 3-torus creates a colouring.**  The crossing function of two
transpositions is trivial on the parallels of the solid tori; a vertical and a planar loop are sent
to the two transpositions. -/
theorem isColourable_of_torusY (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube torusYChart ρ (flatYEnds.symm (e j)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.FlatTorus.orientation 3) T (fun _ => 0)
      (fun _ => 1) oN) : IsColourable (Equiv.Perm (Fin 3)) N := by
  have : LocallyPathConnectedSpace (Manifold.FlatTorus 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : PathConnectedSpace (Manifold.FlatTorus 3) :=
    pathConnectedSpace_iff_connectedSpace.2
      (inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3))))
  obtain ⟨ε, -, -, hεf⟩ := hs.exists_continuousMap_complementOf_factor
  let Θ : L.complementOf Finset.univ ≃ₜ LinkCompl :=
    Homeomorph.setCongr (coe_complementOf_univ hρ hT)
  obtain ⟨wallT, liftT, conePT, coneVT, hd⟩ := exists_isSheetData
  let A : C(LinkCompl, Circle) := ⟨fun q => sheetA wallT conePT q,
    continuousOn_iff_continuous_domRestrict.1 hd.continuousOn_sheetA⟩
  let B : C(LinkCompl, Circle) := ⟨fun q => sheetB liftT coneVT q,
    continuousOn_iff_continuous_domRestrict.1 hd.continuousOn_sheetB⟩
  have hA : ∀ q : LinkCompl, A q = sheetA wallT conePT q := fun _ => rfl
  have hB : ∀ q : LinkCompl, B q = sheetB liftT coneVT q := fun _ => rfl
  obtain ⟨Ψ, hΨ⟩ := exists_isSheetCocycle A B (fun q => hd.sheetA_ne_one_or q.2)
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  -- the vertical and the planar loop
  let cv : C(ℝ, LinkCompl) := ⟨fun s => ⟨toTorus (-6 + 16 * s, 82 / 5), toTorus_vertical_notMem s⟩,
    Continuous.subtype_mk (continuous_toTorus.comp (by fun_prop)) _⟩
  let cp : C(ℝ, LinkCompl) := ⟨fun s => ⟨toTorus (-6, 82 / 5 + s * (28 * Real.pi * Complex.I)),
    toTorus_planar_notMem s⟩, Continuous.subtype_mk (continuous_toTorus.comp (by fun_prop)) _⟩
  let y₀ : L.complementOf Finset.univ := Θ.symm (cv 0)
  have hv₀ : Θ y₀ = cv 0 := Θ.apply_symm_apply _
  have hv₁ : Θ y₀ = cv 1 := Subtype.ext (by
    show toTorus (-6 + 16 * 0, 82 / 5) = toTorus (-6 + 16 * 1, 82 / 5)
    rw [← toTorus_add_period (-6 + 16 * 0, 82 / 5) 1 0 0]
    simp [period])
  have hp₀ : Θ y₀ = cp 0 := Subtype.ext (by
    show toTorus (-6 + 16 * 0, 82 / 5) = toTorus (-6, 82 / 5 + ((0 : ℝ) : ℂ) * _)
    simp)
  have hp₁ : Θ y₀ = cp 1 := Subtype.ext (by
    show toTorus (-6 + 16 * 0, 82 / 5) = toTorus (-6, 82 / 5 + ((1 : ℝ) : ℂ) * _)
    rw [← toTorus_add_period (-6 + 16 * 0, 82 / 5) 0 1 0]
    simp [period])
  obtain ⟨φ, hφ, hkill⟩ := hΨ.exists_monoidHom (Θ y₀)
  obtain ⟨ψ, hψ⟩ := hεf y₀ (φ.comp (FundamentalGroup.map (Θ : C(_, LinkCompl)) y₀))
    fun i γ hγ g hg => by
      refine hkill ((Θ : C(_, LinkCompl)).comp γ) ?_ _ (hg.map _)
      obtain ⟨a, ha⟩ := exists_psi_parallel_eq_one hd hA hB hΨ (Equiv.swap_mul_self 0 1)
        (Equiv.swap_mul_self 1 2) (flatYEnds.symm (e i))
        (((Θ : C(_, LinkCompl)).comp γ).comp ⟨Circle.exp, Circle.exp.continuous⟩) fun s => by
          show (γ (Circle.exp s) : Manifold.FlatTorus 3) = _
          rw [hγ, hT i, placeTube_of_norm_le_one _ hρ _ _ (by simp), stdTube_arg_exp]
      exact (hΨ.circleLoop_eq_one_iff _ a).2 ha
  obtain ⟨gv, hgv⟩ := (map_homeomorph_bijective Θ y₀).2
    (fromPath (Path.Homotopic.Quotient.mk ((arcPath cv 0 1).cast hv₀ hv₁)))
  obtain ⟨gp, hgp⟩ := (map_homeomorph_bijective Θ y₀).2
    (fromPath (Path.Homotopic.Quotient.mk ((arcPath cp 0 1).cast hp₀ hp₁)))
  have hψv : ψ (FundamentalGroup.map ε y₀ gv) = (Equiv.swap 1 2)⁻¹⁻¹ := by
    refine (DFunLike.congr_fun hψ gv).trans ?_
    rw [MonoidHom.comp_apply, hgv, hφ, apply_cast Ψ, psi_vertical hd hA hB hΨ cv fun _ => rfl]
  have hψp : ψ (FundamentalGroup.map ε y₀ gp) = (Equiv.swap 0 1)⁻¹ := by
    refine (DFunLike.congr_fun hψ gp).trans ?_
    rw [MonoidHom.comp_apply, hgp, hφ, apply_cast Ψ, psi_planar hd hA hB hΨ cp fun _ => rfl]
  refine ⟨ε y₀, ψ, FundamentalGroup.map ε y₀ gv, FundamentalGroup.map ε y₀ gp, ?_⟩
  rw [hψv, hψp]
  decide

/-! ### The move of a pair -/

/-- A Dehn surgery along the solid tori of a clasper in the complement of a knot moves the pair. -/
theorem exists_isNullSurgeryResult_of_isOrientedDehnSurgery {M N : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {K : Knot.Link (𝓡 3) M 1} {C : GraphClasper o K.carrier} {U : Set M}
    {κ : Fin C.numEdges × Bool → ℝ × ℂ → M} (hU : C.IsSurgeryTube U κ) (hK : ∀ t, K 0 t ∉ U) {c : ℕ}
    {L : Knot.Link (𝓡 3) M c} {T : Knot.Tube L} {e : Fin c ≃ Fin C.numEdges × Bool}
    (hT : ∀ j, T j = κ (e j))
    (hs : Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) oN) :
    ∃ K' : Knot.Link (𝓡 3) N 1, IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ oN K' := by
  obtain ⟨f, ν, hf⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hs
  have hκ : (fun y => (T (e.symm y) : ℝ × ℂ → M)) = κ := funext fun y => by
    rw [hT, Equiv.apply_symm_apply]
  have hf' : IsFramedSurgery o κ oN f fun y => ν (e.symm y) := hκ ▸ hf.reindex e.symm
  have : T2Space N := hf.t2Space
  obtain ⟨K', hK'⟩ := exists_link_of_isFramedSurgery hf' K fun i t ht =>
    hU.subset_compl_tubeCores (mem_iUnion.2 ⟨i, t, rfl⟩) ht
  let e' : (Σ _ : (Finset.univ : Finset (Fin 1)), Fin C.numEdges × Bool) ≃
      Fin C.numEdges × Bool :=
    { toFun := fun x => x.2
      invFun := fun x => ⟨⟨0, Finset.mem_univ _⟩, x⟩
      left_inv := fun x => by obtain ⟨⟨i, hi⟩, x⟩ := x; obtain rfl := Subsingleton.elim i 0; rfl
      right_inv := fun _ => rfl }
  exact ⟨K', fun _ => U, fun _ => κ, f, _, K', fun i _ => ⟨hU, hK⟩,
    fun a _ b _ hab => (hab (Subsingleton.elim a b)).elim, hf'.reindex e', hK' 0,
    Knot.Link.IsotopicB.refl _⟩

/-- The radius of the circle round the hole of a leaf. -/
theorem norm_leafCircle_snd (t : ℝ) : ‖(leafCircle t).2‖ = 3 / 4 := by
  rw [leafCircle, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  norm_num

/-- A small circle of the 3-torus above the node of the Y-graph. -/
def torusCircle : Knot.Link (𝓡 3) (Manifold.FlatTorus 3) 1 where
  toFun _ t := toTorus ((8, -slotDir 1) + leafCircle t)
  contMDiff' _ := contMDiff_toTorus.comp (contDiff_const.add contDiff_leafCircle).contMDiff
  periodic' _ t := by
    show toTorus (_ + leafCircle (t + 2 * Real.pi)) = toTorus (_ + leafCircle t)
    simp only [leafCircle]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  mfderiv_ne_zero' _ t := by
    refine mfderiv_comp_ne_zero_of_preservesAt (g := fun t => (8, -slotDir 1) + leafCircle t)
      (preserves_toTorus _) ((contMDiff_toTorus _).mdifferentiableAt (by simp))
      ((contDiff_const.add contDiff_leafCircle).differentiable (by simp) t).mdifferentiableAt ?_
    rw [mfderiv_eq_fderiv, fderiv_const_add]
    exact fderiv_leafCircle_ne_zero t
  injective' i j s t hst := by
    refine ⟨Subsingleton.elim i j, exists_int_of_exp_mul_I_eq ?_⟩
    have h := eq_of_toTorus_eq hst (by simp [leafCircle]) (by
      have h1 := norm_sub_le (leafCircle t).2 (leafCircle s).2
      rw [norm_leafCircle_snd, norm_leafCircle_snd] at h1
      simpa using h1.trans_lt (by linarith [Real.two_le_pi]))
    simpa [leafCircle] using congrArg Prod.snd h

/-- The charts of the Y-graph miss the small circle. -/
theorem torusYChart_notMem (a : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ} (hp : p ∈ chartDomain a) :
    torusYChart a p ∉ torusCircle.carrier := by
  rintro ⟨_, ⟨i, rfl⟩, t, ht⟩
  obtain ⟨l, m, n, h⟩ := toTorus_eq_toTorus_iff.1
    (show toTorus _ = toTorus (torusYModel a p) from ht)
  have h1 : (torusYModel a p).1 = 8 + 16 * l := by
    have := congrArg Prod.fst h
    simpa [leafCircle, period_fst] using this
  have hl : ∀ x : ℝ, -4 < x → x < 1 → x ≠ 8 + 16 * l := fun x h₁ h₂ h₃ => by
    have h₄ : (-1 : ℝ) < l := by linarith
    have h₅ : (l : ℝ) < 0 := by linarith
    have h₆ : (-1 : ℤ) < l := by exact_mod_cast h₄
    have h₇ : l < (0 : ℤ) := by exact_mod_cast h₅
    omega
  rcases a with k | d | v
  · obtain ⟨hp1, hp2⟩ := bound_of_mem_leafDomain (show p ∈ leafDomain from hp)
    have hp1 := abs_lt.1 hp1
    fin_cases k
    · refine hl _ ?_ ?_ h1
      · show -4 < p.1 - 3 * dip p.2
        linarith [dip_le_one p.2]
      · show p.1 - 3 * dip p.2 < 1
        linarith [dip_nonneg p.2]
    · have h2 : slotDir 1 * (31 / 5 - p.2) - (leafCircle t).2 = (period l m n).2 := by
        have h3 : slotDir 1 * (26 / 5 - p.2) = -slotDir 1 + (leafCircle t).2 + (period l m n).2 :=
          congrArg Prod.snd h
        linear_combination h3
      have h3 : ‖slotDir 1 * (31 / 5 - p.2)‖ = ‖31 / 5 - p.2‖ := by
        rw [norm_mul, norm_slotDir, one_mul]
      have h4 : ‖(31 / 5 : ℂ)‖ = 31 / 5 := by norm_num
      have h5 := norm_sub_le (31 / 5 : ℂ) p.2
      have h6 := norm_sub_norm_le (31 / 5 : ℂ) p.2
      have h7 := norm_sub_le (slotDir 1 * (31 / 5 - p.2)) (leafCircle t).2
      rw [h2, h3, norm_leafCircle_snd] at h7
      obtain ⟨rfl, rfl⟩ := eq_zero_of_norm_period_snd_lt
        (show ‖(period l m n).2‖ < 28 * Real.pi by linarith [Real.two_le_pi])
      have h8 : (period l 0 0).2 = 0 := by simp [period]
      rw [h8, sub_eq_zero] at h2
      rw [h2, norm_leafCircle_snd] at h3
      linarith
    · exact hl p.1 (by linarith) hp1.2 h1
  · exact d.elim0
  · have hp1 := abs_lt.1 (bound_of_mem_nodeDomain (show p ∈ nodeDomain from hp)).1
    exact hl p.1 (by linarith) hp1.2 h1

/-- The charts of the Y-graph form an atlas in the complement of the small circle. -/
theorem isAtlas_torusCircleY :
    IsAtlas (Manifold.FlatTorus.orientation 3) torusCircle.carrier torusY.leaf torusY.diskLeaf
      torusY.node torusY.edge flatYEnds (fun _ => false) torusYChart := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := isAtlas_torusY
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun l p hp => torusYChart_notMem (Sum.inl l) hp,
    fun v p hp => torusYChart_notMem (Sum.inr (Sum.inr v)) hp, fun d => d.elim0⟩

/-- The Y-graph of the 3-torus in the complement of the small circle. -/
def torusCircleY : GraphClasper (Manifold.FlatTorus.orientation 3) torusCircle.carrier :=
  { torusY with exists_atlas' := ⟨flatYEnds, fun _ => false, torusYChart, isAtlas_torusCircleY⟩ }

/-- It is a Y-graph. -/
theorem isYGraph_torusCircleY : torusCircleY.IsYGraph :=
  ⟨rfl, rfl, rfl, isConnected_torusY_carrier⟩

/-- **A surgery on a Y-graph which is no null move.**  Surgery on the Y-graph of the 3-torus, in
the complement of a knot, gives a knot of a connected closed 3-manifold with a colouring. -/
theorem exists_isNullSurgeryResult_torusCircleY :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K' : Knot.Link (𝓡 3) N.carrier 1),
      IsNullSurgeryResult torusCircle (fun _ : Fin 1 => torusCircleY) Finset.univ
        N.orientation K' ∧ PathConnectedSpace N.carrier ∧
      IsColourable (Equiv.Perm (Fin 3)) N.carrier := by
  obtain ⟨c, e, L, T, N, hT, hs, -⟩ := exists_isOrientedDehnSurgery_mul_ne_mul
  have : LocallyPathConnectedSpace (Manifold.FlatTorus 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : PathConnectedSpace (Manifold.FlatTorus 3) :=
    pathConnectedSpace_iff_connectedSpace.2
      (inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3))))
  have hU : torusCircleY.IsSurgeryTube (⋃ a, torusYChart a '' chartDomain a)
      (fun v => placeTube torusYChart discCompress (flatYEnds.symm v)) :=
    ⟨flatYEnds, fun _ => false, torusYChart, isAtlas_torusCircleY, rfl, fun x t w hw =>
      (congrArg (fun z => placeTube torusYChart discCompress z (t, w))
        (flatYEnds.symm_apply_apply x)).trans
          (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)⟩
  obtain ⟨K', hK'⟩ := exists_isNullSurgeryResult_of_isOrientedDehnSurgery hU (fun t ht => by
    obtain ⟨a, p, hp, h⟩ := mem_iUnion.1 ht
    exact torusYChart_notMem a hp (mem_iUnion.2 ⟨0, t, h.symm⟩)) hT hs
  exact ⟨N, K', hK', hs.pathConnectedSpace,
    isColourable_of_torusY isDiscCompression_discCompress hT hs⟩

end StatementNotions.NullType

end
