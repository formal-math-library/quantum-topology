import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.JSJ
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifertEnd
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# A deep fibre of a Seifert fibration is essential in a torus end

If the longitudes of all fibred solid tori inside a torus end were null-homotopic in it, the
fibration near the end would lift to the covering of the end by a slab of space, which is
impossible.

## Main results

* `Canon.TorusEnd.exists_essential_turn`
-/

noncomputable section

open Set Topology Filter

namespace Canon.TorusEnd

/-- The covering homomorphism of the torus. -/
def planeHom : Multiplicative (ℝ × ℝ) →* Torus where
  toFun v := (Circle.exp v.toAdd.1, Circle.exp v.toAdd.2)
  map_one' := by simp [Prod.one_eq_mk]
  map_mul' u v := by simp [Circle.exp_add, Prod.mk_mul_mk]

theorem isQuotientCoveringMap_planeHom : IsQuotientCoveringMap planeHom planeHom.ker := by
  have hexp : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  have hq : IsOpenQuotientMap (fun v : Multiplicative (ℝ × ℝ) => planeHom v) :=
    (hexp.prodMap hexp).comp
      ⟨Multiplicative.toAdd.surjective, continuous_toAdd, fun s hs => by
        rw [Equiv.image_eq_preimage_symm]
        exact hs.preimage continuous_ofAdd⟩
  refine IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hq.isQuotientMap
    (isDiscrete_iff_discreteTopology.2 ?_)
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2
    ⟨Multiplicative.toAdd ⁻¹' Metric.ball (0 : ℝ × ℝ) 3,
      Metric.isOpen_ball.preimage continuous_toAdd, ?_⟩)
  ext ⟨v, hv⟩
  refine ⟨fun h => ?_, fun h => by simp [show v = 1 from congrArg Subtype.val h]⟩
  have h0 : ∀ t : ℝ, |t| < 3 → Circle.exp t = 1 → t = 0 := fun t ht h1 => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_one.1 h1
    have hm : (m : ℝ) = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        rw [abs_lt] at ht
        nlinarith [Real.pi_gt_three]
      · exact_mod_cast h
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h
        rw [abs_lt] at ht
        nlinarith [Real.pi_gt_three]
    rw [hm, zero_mul]
  have hd : ‖v.toAdd‖ < 3 := by simpa using h
  have h1 := congrArg Prod.fst (MonoidHom.mem_ker.1 hv)
  have h2 := congrArg Prod.snd (MonoidHom.mem_ker.1 hv)
  exact Subtype.ext (Multiplicative.toAdd.injective (Prod.ext
    (h0 _ ((Real.norm_eq_abs _).symm.trans_lt ((norm_fst_le _).trans_lt hd)) h1)
    (h0 _ ((Real.norm_eq_abs _).symm.trans_lt ((norm_snd_le _).trans_lt hd)) h2)))

theorem eq_one_of_pow_eq_one_planeHom_ker (γ : planeHom.ker) {n : ℕ} (hn : 0 < n)
    (h : γ ^ n = 1) : γ = 1 := by
  have := congrArg (fun v : planeHom.ker => (v : Multiplicative (ℝ × ℝ)).toAdd) h
  simp only [SubgroupClass.coe_pow, toAdd_pow, OneMemClass.coe_one, toAdd_one] at this
  exact Subtype.ext (Multiplicative.toAdd.injective ((smul_eq_zero.1 this).resolve_left hn.ne'))

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Some fibred solid torus inside a torus end has a longitude that is essential in the end. -/
theorem exists_essential_turn (hMt : IsTopologicalManifoldWithBoundary 3 M)
    (hM : manifoldInterior 3 M = univ) {F : Set (Set M)} (hF : IsSeifertFibration F)
    (e : C(Torus × Ioc (0 : ℝ) 1, M)) (he : IsClosedEmbedding e) (ho : IsOpen (below e 1)) :
    ∃ (p : ℤ) (k : ℕ) (φ : SolidTorus → M) (w : ClosedDisc)
      (b : C(Circle, Torus × Ioc (0 : ℝ) 1)), 0 < k ∧ IsEmbedding φ ∧
      (∀ t, φ '' fibredSolidTorusFiber p k t ∈ F) ∧ (∀ z, e (b z) = φ (z, w)) ∧
      curveClass b ≠ 1 := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  -- the union of the fibres inside the end
  set W : Set M := {y | ∀ C ∈ F, y ∈ C → C ⊆ below e 1}
  have hWo : IsOpen W := isOpen_fibres_subset hM hF ho
  have hWe : W ⊆ below e 1 := fun y hy =>
    let ⟨C, ⟨hC, hyC⟩, _⟩ := hF.1.2 y
    hy C hC hyC hyC
  have hWr : ∀ y : W, (y : M) ∈ range e := fun y => image_subset_range _ _ (hWe y.2)
  obtain ⟨a, ha, ha1, haC⟩ := exists_level he ho hF (s := 1) ⟨one_pos, le_rfl⟩
  have haW : upTo e a ⊆ W := fun y hy C hC hyC => haC C hC ⟨y, hyC, hy⟩
  have hWM := manifoldInterior_eq_univ_of_isOpen hM hWo
  have := hMt.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace W := hWo.locallyPathConnectedSpace
  let FW := {D : Set W | D.Nonempty ∧ ∃ C ∈ F, Subtype.val ⁻¹' C = D}
  have hsat : ∀ C ∈ F, (C ∩ range (Subtype.val : W → M)).Nonempty →
      C ⊆ range (Subtype.val : W → M) := by
    rw [Subtype.range_val]
    rintro C hC ⟨y, hyC, hyW⟩ z hz C' hC' hz'
    obtain rfl := (hF.1.2 z).unique ⟨hC, hz⟩ ⟨hC', hz'⟩
    exact hyW C hC hyC
  have hFW : IsSeifertFibration FW :=
    SeifertEuclidean.isSeifertFibration_preimage hM hF hWo.isOpenEmbedding_subtypeVal hsat
  -- the rescaled end
  let sc : Torus × Ioc (0 : ℝ) 1 → Torus × Ioc (0 : ℝ) 1 := fun x =>
    (x.1, ⟨a * x.2, mul_pos ha x.2.2.1,
      (mul_le_of_le_one_right ha.le x.2.2.2).trans ha1.le⟩)
  have hscc : Continuous sc := by fun_prop
  have hsci : Function.Injective sc := fun x y h =>
    Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (mul_left_cancel₀ ha.ne'
      (congrArg Subtype.val (Prod.ext_iff.1 h).2)))
  have hup : range (e ∘ sc) = upTo e a := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨sc x, mul_le_of_le_one_right ha.le x.2.2.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x.1, ⟨x.2 / a, div_pos x.2.2.1 ha, (div_le_one ha).2 hx⟩), congrArg e
        (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ ha.ne')))⟩
  let e' : Torus × Ioc (0 : ℝ) 1 → W := fun x =>
    ⟨e (sc x), haW (hup ▸ mem_range_self (f := e ∘ sc) x)⟩
  have he' : IsClosedEmbedding e' := by
    refine ⟨IsEmbedding.of_comp ((e.continuous.comp hscc).subtype_mk _) continuous_subtype_val
      (he.isEmbedding.comp ?_), ?_⟩
    · exact IsEmbedding.id.prodMap (IsEmbedding.of_comp
        (f := fun t : Ioc (0 : ℝ) 1 => (⟨a * t, mul_pos ha t.2.1,
          (mul_le_of_le_one_right ha.le t.2.2).trans ha1.le⟩ : Ioc (0 : ℝ) 1))
        (g := Subtype.val) (by fun_prop) continuous_subtype_val
        ((Homeomorph.mulLeft₀ a ha.ne').isEmbedding.comp IsEmbedding.subtypeVal))
    · rw [show range e' = Subtype.val ⁻¹' upTo e a from ?_]
      · exact (isClosed_upTo he a).preimage continuous_subtype_val
      ext y
      rw [← hup]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩,
        fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have ho' : IsOpen (below e' 1) := by
    rw [show below e' 1 = Subtype.val ⁻¹' below e a from ?_]
    · exact (isOpen_below he ho ha1.le).preimage continuous_subtype_val
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sc x, mul_lt_of_lt_one_right ha hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x.1, ⟨x.2 / a, div_pos x.2.2.1 ha, ((div_lt_one ha).2 hx).le⟩),
        (div_lt_one ha).2 hx, Subtype.ext (Eq.trans (congrArg e
          (show sc (x.1, _) = x from Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ ha.ne')))) hxy)⟩
  -- the covering pulled back from the plane
  let back : C(W, Torus × Ioc (0 : ℝ) 1) :=
    ⟨fun y => he.isEmbedding.toHomeomorph.symm ⟨y, hWr y⟩,
      he.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk hWr)⟩
  have hback : ∀ y, e (back y) = y := fun y =>
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨y, hWr y⟩)
  let r : C(W, Torus) := (⟨Prod.fst, continuous_fst⟩ : C(Torus × Ioc (0 : ℝ) 1, Torus)).comp back
  have hP := isQuotientCoveringMap_planeHom
  let := pullbackMulAction hP r
  have hπ := isQuotientCoveringMap_pullback_fst hP r
  set π := fun y : {y : W × Multiplicative (ℝ × ℝ) // r y.1 = planeHom y.2} => y.1.1
  have := hπ.isCancelSMul
  have hroots : ∀ x, (SeifertCovering.fibreRoots π FW x : Set planeHom.ker) ⊆ {1} := by
    intro x γ hγ
    have huniq : ∀ C ∈ FW, ∀ C' ∈ FW, ∀ z ∈ C, z ∈ C' → C = C' := fun C hC C' hC' z hz hz' =>
      (hFW.1.2 z).unique ⟨hC, hz⟩ ⟨hC', hz'⟩
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ := hFW.1.2 (π x)
    obtain ⟨p, k, φ, hk, -, hφ, hn, hfib⟩ := hFW.2.2 C hC
    obtain ⟨t₀, ht₀⟩ := subset_of_mem_nhdsSet hn hxC
    obtain ⟨L, γ₀, s, -, hL0, hLv, hint, hroots⟩ :=
      SeifertCovering.exists_lift_turn hπ huniq hk hφ ht₀ hfib
    rw [← hL0, hroots] at hγ
    obtain ⟨n, hn, j, hj⟩ := hγ
    suffices h1 : γ₀ = 1 from eq_one_of_pow_eq_one_planeHom_ker γ hn (by rw [hj, h1, one_zpow])
    -- the longitude lifts to a closed path
    let b : C(Circle, Torus × Ioc (0 : ℝ) 1) :=
      ⟨fun z => back (φ (z, t₀.2)), back.continuous.comp (hφ.continuous.comp (by fun_prop))⟩
    have hval : ∀ t, (Subtype.val ∘ φ) '' fibredSolidTorusFiber p k t ∈ F := fun t => by
      obtain ⟨⟨y, hy⟩, D, hD, hDt⟩ := hfib t
      have hDW := hsat D hD ⟨y, show y ∈ Subtype.val ⁻¹' D from hDt ▸ hy, y, rfl⟩
      rwa [image_comp, ← hDt, image_preimage_eq_of_subset hDW]
    have hb : curveClass b = 1 :=
      hno p k (Subtype.val ∘ φ) t₀.2 b hk (IsEmbedding.subtypeVal.comp hφ) hval
        fun z => hback _
    have hnull : (Path.Homotopic.Quotient.mk (circlePath.map b.continuous)).map
        ⟨Prod.fst, continuous_fst⟩ = .refl ((b 1).1) :=
      (congrArg (fun q => FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (b 1) q) hb).trans
        (map_one (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ (b 1)))
    set y₀ := (L (0, t₀.2)).1.2
    set y₁ := (L (2 * Real.pi, t₀.2)).1.2
    have hL : ∀ s, planeHom (L (s, t₀.2)).1.2 = (b (Circle.exp s)).1 := fun s => by
      rw [← (L (s, t₀.2)).2]
      show r (π (L (s, t₀.2))) = _
      rw [hLv]
      rfl
    have hy0 : planeHom y₀ = (b 1).1 := by rw [hL, Circle.exp_zero]
    have hy1 : planeHom y₁ = (b 1).1 := by rw [hL, Circle.exp_two_pi]
    let Γ : Path y₀ y₁ :=
      { toFun := fun t => (L (2 * Real.pi * (t : ℝ), t₀.2)).1.2
        continuous_toFun := (continuous_snd.comp continuous_subtype_val).comp
          (L.continuous.comp (by fun_prop))
        source' := by simp [y₀]
        target' := by simp [y₁] }
    have hm := hP.isCoveringMap.monodromy_eq_of_map_eq
      (γ := (Path.Homotopic.Quotient.mk (circlePath.map b.continuous)).map
        ⟨Prod.fst, continuous_fst⟩)
      (ex := ⟨y₀, hy0⟩) (ey := ⟨y₁, hy1⟩) (Γ := Path.Homotopic.Quotient.mk Γ)
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hL _)))
    rw [hnull] at hm
    have hy : y₀ = y₁ := congrArg Subtype.val
      ((congrFun hP.isCoveringMap.monodromy_refl ⟨y₀, hy0⟩).symm.trans hm)
    have hend : L (2 * Real.pi, t₀.2) = γ₀ • L (0, t₀.2) := by
      simpa using hint 1 0 t₀.2
    refine IsCancelSMul.right_cancel γ₀ 1 (L (0, t₀.2)) ?_
    rw [one_smul, ← hend]
    refine Subtype.ext (Prod.ext ?_ hy.symm)
    show π (L (2 * Real.pi, t₀.2)) = π (L (0, t₀.2))
    rw [hLv, hLv]
    simp [SeifertCovering.torusCover]
  -- the lifted end
  have hX : manifoldInterior 3 {y : W × Multiplicative (ℝ × ℝ) // r y.1 = planeHom y.2} = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨f, hf, hfπ⟩ := hπ.isCoveringMap.isLocalHomeomorph y
      obtain ⟨c, hc⟩ : π y ∈ manifoldInterior 3 W := hWM ▸ mem_univ _
      exact ⟨f.trans c, hf, show f y ∈ c.source from congrFun hfπ y ▸ hc⟩
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isCoveringMap.isLocalHomeomorph
  have hmem : ∀ v : slab,
      r (e' (endExp (slabCover v))) = planeHom (Multiplicative.ofAdd (v.1 0, v.1 1)) := fun v => by
    show (back (e' (endExp (slabCover v)))).1 = _
    rw [show back (e' (endExp (slabCover v))) = sc (endExp (slabCover v)) from
      he.injective (hback _)]
    rfl
  let Ψ : C(slab, {y : W × Multiplicative (ℝ × ℝ) // r y.1 = planeHom y.2}) :=
    ⟨fun v => ⟨(e' (endExp (slabCover v)), Multiplicative.ofAdd (v.1 0, v.1 1)), hmem v⟩,
      ((he'.continuous.comp (endExp.continuous.comp slabCover.continuous)).prodMk
        (continuous_ofAdd.comp (by fun_prop))).subtype_mk hmem⟩
  have hinj : Function.Injective Ψ := fun v v' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    have h3 := Prod.ext_iff.1 (Multiplicative.ofAdd.injective h2)
    fin_cases i
    · exact h3.1
    · exact h3.2
    · exact congrArg (fun x : Torus × Ioc (0 : ℝ) 1 => (x.2 : ℝ)) (he'.injective h1)
  refine false_of_lift (F' := SeifertCovering.liftedFibres π FW) he' ho' hπ.isCoveringMap
    (fun _ => rfl) hinj ?_ ?_ hWM hX hFW (SeifertCovering.isSeifertFibration_lift hπ hroots hFW)
  · rintro _ ⟨C, -, y, hy, rfl⟩
    exact (isPathConnected_pathComponentIn (F := π ⁻¹' C) hy).isConnected.isPreconnected
  · rintro _ ⟨C, hC, y, -, rfl⟩
    exact ⟨C, hC, pathComponentIn_subset (F := π ⁻¹' C)⟩

end Canon.TorusEnd

end
