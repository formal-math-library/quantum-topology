/-
The torus below a coordinate plane of a quotient.
-/
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homotopy.Lifting

/-!
# A torus below a plane

Let a group act on a simply connected space with coordinates `((s, t), h)`, each element either
adding integers to `(s, t)` or negating `h`, every pair of integers occurring.  The plane `h = 1`
covers a collared torus in the quotient.  The loops of the torus and those of its complement
have images of finite index in the fundamental group of the quotient, and the complement
injects, as each of its pieces upstairs is a slab.

## Main results

* `Geometrisation.finiteIndex_range_map_of_lifts`: enough loops give an image of finite index.
* `Geometrisation.exists_torus_of_coordinates`: the torus.
* `Geometrisation.exists_injective_torus_of_coordinates`: a torus below a plane with a band
  moved only by integer translations, whose loops do not die.
-/

noncomputable section

open Set Function Topology

namespace Geometrisation

variable {Y H G : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [TopologicalSpace H]
  [Group G] [MulAction G Y] {q : Y → H}

/-- If the deck transformations in a subgroup of finite index are ends of lifts of loops, the
loops have an image of finite index. -/
theorem finiteIndex_range_map_of_lifts (hq : IsQuotientCoveringMap q G) {A : Type*}
    [TopologicalSpace A] (f : C(A, H)) {a : A} {y : Y} (hy : q y = f a) (K : Subgroup G)
    [K.FiniteIndex]
    (hloop : ∀ g ∈ K, ∃ (σ : Path a a) (τ : Path y (g • y)), ∀ t, q (τ t) = f (σ t)) :
    (FundamentalGroup.map f a).range.FiniteIndex := by
  let φ : FundamentalGroup H (f a) ≃* G :=
    (hq.fundamentalGroupEquiv ⟨y, hy⟩).trans (MulEquiv.inv' G).symm
  have hle : K.comap φ.toMonoidHom ≤ (FundamentalGroup.map f a).range := by
    intro x hx
    obtain ⟨σ, τ, hστ⟩ := hloop (φ x)⁻¹ (K.inv_mem hx)
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk σ),
      (hq.fundamentalGroupEquiv ⟨y, hy⟩).injective ?_⟩
    have hx' : hq.fundamentalGroupEquiv ⟨y, hy⟩ x = MulOpposite.op (φ x)⁻¹ := by simp [φ]
    rw [hx']
    refine hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
    have hend : q ((φ x)⁻¹ • y) = f a := (hq.map_smul _).trans hy
    refine (congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq
      (ex := ⟨y, hy⟩) (ey := ⟨_, hend⟩) (Path.Homotopic.Quotient.mk τ) ?_)).symm
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hστ))
  have : (K.comap φ.toMonoidHom).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap_of_surjective _ φ.surjective]; exact
      Subgroup.FiniteIndex.index_ne_zero⟩
  exact Subgroup.finiteIndex_of_le hle

/-- The quotient of the line by the integers. -/
private def circleProj (s : ℝ) : Circle := Circle.exp (2 * Real.pi * s)

/-- The quotient of the line by the integers is continuous. -/
private theorem continuous_circleProj : Continuous circleProj := by
  unfold circleProj
  fun_prop

/-- The quotient of the line by the integers is open. -/
private theorem isOpenQuotientMap_circleProj : IsOpenQuotientMap circleProj :=
  ⟨Circle.exp_surjective.comp fun s => ⟨s / (2 * Real.pi), by field_simp⟩, continuous_circleProj,
    isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap⟩

/-- Two numbers have one image when they differ by an integer. -/
private theorem circleProj_eq_iff {s t : ℝ} :
    circleProj s = circleProj t ↔ ∃ m : ℤ, s = t + m := by
  refine Circle.exp_eq_exp.trans (exists_congr fun m => ?_)
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · intro h
    exact mul_left_cancel₀ hπ.ne' (h.trans (by ring))
  · rintro rfl
    ring

omit [SimplyConnectedSpace Y] in
/-- A band of levels in which the group only translates gives a collared torus. -/
private theorem exists_collar_of_coordinates (hq : IsQuotientCoveringMap q G)
    (Ψ : Y ≃ₜ (ℝ × ℝ) × ℝ) {σ : ℝ → ℝ} (hσ : IsOpenEmbedding σ)
    (hd : ∀ (g : G) (x : Y), (Ψ x).2 ∈ range σ → (Ψ (g • x)).2 ∈ range σ →
      ∃ i j : ℤ, Ψ (g • x) = Ψ x + (((i : ℝ), (j : ℝ)), 0))
    (hint : ∀ i j : ℤ, ∃ g : G, ∀ x, Ψ (g • x) = Ψ x + (((i : ℝ), (j : ℝ)), 0)) :
    ∃ e : Canon.Torus × ℝ → H, IsOpenEmbedding e ∧
      ∀ p : (ℝ × ℝ) × ℝ, e (Prod.map (Prod.map circleProj circleProj) id p) =
        q (Ψ.symm (p.1, σ p.2)) := by
  let Q : (ℝ × ℝ) × ℝ → Canon.Torus × ℝ := Prod.map (Prod.map circleProj circleProj) id
  have hQ : IsOpenQuotientMap Q :=
    (isOpenQuotientMap_circleProj.prodMap isOpenQuotientMap_circleProj).prodMap
      IsOpenQuotientMap.id
  let F : (ℝ × ℝ) × ℝ → H := fun p => q (Ψ.symm (p.1, σ p.2))
  have hFper : ∀ p p', Q p = Q p' → F p = F p' := by
    rintro ⟨⟨s, t⟩, r⟩ ⟨⟨s', t'⟩, r'⟩ h
    simp only [Q, Prod.map_apply, id, Prod.mk.injEq] at h
    obtain ⟨⟨hs, ht⟩, rfl⟩ := h
    obtain ⟨i, hi⟩ := circleProj_eq_iff.1 hs
    obtain ⟨j, hj⟩ := circleProj_eq_iff.1 ht
    obtain ⟨g, hg⟩ := hint i j
    refine (congrArg q ?_).trans (hq.map_smul g)
    apply Ψ.injective
    rw [hg, Ψ.apply_symm_apply, Ψ.apply_symm_apply]
    simp [hi, hj]
  let e : Canon.Torus × ℝ → H := fun p => F (surjInv hQ.surjective p)
  have heQ : e ∘ Q = F := funext fun p => hFper _ _ (surjInv_eq hQ.surjective (Q p))
  have hFopen : IsOpenMap F := hq.isOpenQuotientMap.isOpenMap.comp
    (Ψ.symm.isOpenMap.comp (IsOpenMap.id.prodMap hσ.isOpenMap))
  have hec : Continuous e := hQ.isQuotientMap.continuous_iff.2 (by
    rw [heQ]; exact hq.isOpenQuotientMap.continuous.comp (Ψ.symm.continuous.comp
      (continuous_fst.prodMk (hσ.continuous.comp continuous_snd))))
  have hinj : Injective e := by
    intro a b hab
    obtain ⟨p, rfl⟩ := hQ.surjective a
    obtain ⟨p', rfl⟩ := hQ.surjective b
    rw [← comp_apply (f := e) (g := Q), ← comp_apply (f := e) (g := Q), heQ] at hab
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 hab
    have hg' : g • Ψ.symm (p'.1, σ p'.2) = Ψ.symm (p.1, σ p.2) := hg
    obtain ⟨i, j, hij⟩ := hd g (Ψ.symm (p'.1, σ p'.2))
      (by rw [Ψ.apply_symm_apply]; exact mem_range_self _)
      (by rw [hg', Ψ.apply_symm_apply]; exact mem_range_self _)
    have h := hij
    rw [hg', Ψ.apply_symm_apply, Ψ.apply_symm_apply] at h
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact Prod.ext (Prod.ext (circleProj_eq_iff.2 ⟨i, h1⟩) (circleProj_eq_iff.2 ⟨j, h2⟩)) (hσ.injective h3)
  have he : IsOpenEmbedding e := .of_continuous_injective_isOpenMap hec hinj fun W hW => by
    have : e '' W = F '' (Q ⁻¹' W) := by
      rw [← heQ, image_comp, image_preimage_eq _ hQ.surjective]
    rw [this]
    exact hFopen _ (hW.preimage hQ.continuous)
  exact ⟨e, he, fun p => congrFun heQ p⟩

/-- **The torus.**  The coordinate plane `h = 1` covers a collared torus with the stated loops. -/
theorem exists_torus_of_coordinates (hq : IsQuotientCoveringMap q G) (Ψ : Y ≃ₜ (ℝ × ℝ) × ℝ)
    (hd : ∀ g : G, (∃ i j : ℤ, ∀ x, Ψ (g • x) = Ψ x + (((i : ℝ), (j : ℝ)), 0)) ∨
      ∀ x, (Ψ (g • x)).2 = -(Ψ x).2)
    (hint : ∀ i j : ℤ, ∃ g : G, ∀ x, Ψ (g • x) = Ψ x + (((i : ℝ), (j : ℝ)), 0)) :
    ∃ (e : Canon.Torus × ℝ → H) (he : IsOpenEmbedding e),
      (∀ a, (FundamentalGroup.map (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ :
        C(Canon.Torus, H)) a).range.FiniteIndex) ∧
      ∀ z : ↥(range fun t => e (t, 0))ᶜ,
        let j : C(↥(range fun t => e (t, 0))ᶜ, H) := ⟨Subtype.val, continuous_subtype_val⟩
        Injective (FundamentalGroup.map j z) ∧ (FundamentalGroup.map j z).range.FiniteIndex := by
  -- the elements that keep the levels
  let K : Subgroup G :=
    { carrier := {g | ∀ x, (Ψ (g • x)).2 = (Ψ x).2}
      one_mem' := fun x => by rw [one_smul]
      mul_mem' := fun {g h} hg hh x => by rw [mul_smul, hg, hh]
      inv_mem' := fun {g} hg x => by rw [← hg (g⁻¹ • x), smul_inv_smul] }
  have hKd : ∀ g, g ∉ K → ∀ x, (Ψ (g • x)).2 = -(Ψ x).2 := fun g hg =>
    (hd g).resolve_left fun ⟨i, j, h⟩ => hg fun x => by simp [h x]
  have hKt : ∀ g ∈ K, ∃ i j : ℤ, ∀ x, Ψ (g • x) = Ψ x + (((i : ℝ), (j : ℝ)), 0) := fun g hg =>
    (hd g).resolve_right fun h => by
      have h1 := h (Ψ.symm ((0, 0), 1))
      rw [hg (Ψ.symm ((0, 0), 1)), Ψ.apply_symm_apply] at h1
      norm_num at h1
  have : K.FiniteIndex := by
    by_cases htop : ∀ g, g ∈ K
    · rw [(Subgroup.eq_top_iff' K).2 htop]
      infer_instance
    push Not at htop
    obtain ⟨g₀, hg₀⟩ := htop
    refine ⟨?_⟩
    rw [Subgroup.index_eq_two_iff.2 ⟨g₀, fun b => ?_⟩]
    · norm_num
    by_cases hb : b ∈ K
    · exact Or.inr ⟨hb, fun h => hg₀ (by simpa using K.mul_mem (K.inv_mem hb) h)⟩
    · exact Or.inl ⟨fun x => by rw [mul_smul, hKd b hb, hKd g₀ hg₀, neg_neg], hb⟩
  -- straight lifts
  have hline : ∀ (y : Y), ∀ g ∈ K, ∃ (i j : ℤ) (τ : Path y (g • y)),
      ∀ t, Ψ (τ t) = Ψ y + (t : ℝ) • (((i : ℝ), (j : ℝ)), (0 : ℝ)) := fun y g hg => by
    obtain ⟨i, j, hij⟩ := hKt g hg
    exact ⟨i, j, { toFun := fun t => Ψ.symm (Ψ y + (t : ℝ) • (((i : ℝ), (j : ℝ)), (0 : ℝ)))
                   continuous_toFun := by fun_prop
                   source' := by simp
                   target' := by simp [← hij] }, fun t => Ψ.apply_symm_apply _⟩
  -- the parametrisation
  let κ : ℝ → Circle := circleProj
  have hκ : IsOpenQuotientMap κ := isOpenQuotientMap_circleProj
  have hκc : Continuous κ := hκ.continuous
  have hκeq : ∀ s t, κ s = κ t ↔ ∃ m : ℤ, s = t + m := fun s t => circleProj_eq_iff
  let Q : (ℝ × ℝ) × ℝ → Canon.Torus × ℝ := Prod.map (Prod.map κ κ) id
  have hQ : IsOpenQuotientMap Q := (hκ.prodMap hκ).prodMap IsOpenQuotientMap.id
  let F : (ℝ × ℝ) × ℝ → H := fun p => q (Ψ.symm (p.1, Real.exp p.2))
  obtain ⟨e, he, heQ'⟩ := exists_collar_of_coordinates hq Ψ Real.isOpenEmbedding_exp
    (fun g x ⟨r, hr⟩ ⟨r', hr'⟩ => by
      have hgK : g ∈ K := by
        by_contra h
        linarith [hKd g h x, Real.exp_pos r, Real.exp_pos r']
      obtain ⟨i, j, hij⟩ := hKt g hgK
      exact ⟨i, j, hij x⟩) hint
  have heQ : e ∘ Q = F := funext heQ'
  refine ⟨e, he, ?_⟩
  set T := range fun t => e (t, 0)
  refine ⟨fun a => ?_, fun z => ?_⟩
  · -- the loops of the torus
    obtain ⟨p, hp⟩ := hQ.surjective (a, 0)
    obtain ⟨s, hs⟩ := hκ.surjective a.1
    obtain ⟨t, ht⟩ := hκ.surjective a.2
    refine finiteIndex_range_map_of_lifts hq _ (y := Ψ.symm ((s, t), 1)) ?_ K fun g hg => ?_
    · show q _ = e (a, 0)
      rw [show (a, (0 : ℝ)) = Q ((s, t), 0) by simp [Q, hs, ht], ← comp_apply (f := e) (g := Q),
        heQ]
      simp [F]
    obtain ⟨i, j, τ, hτ⟩ := hline (Ψ.symm ((s, t), 1)) g hg
    refine ⟨{ toFun := fun u => (κ (s + (u : ℝ) * i), κ (t + (u : ℝ) * j))
              continuous_toFun := by fun_prop
              source' := by simp [hs, ht]
              target' := Prod.ext
                ((hκeq _ _).2 ⟨i, by simp⟩ |>.trans hs) ((hκeq _ _).2 ⟨j, by simp⟩ |>.trans ht) },
      τ, fun u => ?_⟩
    show q (τ u) = e (Q ((s + (u : ℝ) * i, t + (u : ℝ) * j), 0))
    rw [← comp_apply (f := e) (g := Q), heQ]
    refine congrArg q (Ψ.injective ?_)
    rw [hτ, Ψ.apply_symm_apply, Ψ.apply_symm_apply]
    simp
  · -- the complement
    intro jmap
    have hT : ∀ y, q y ∈ T ↔ ∃ g : G, (Ψ (g • y)).2 = 1 := by
      intro y
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨p, hp⟩ := hQ.surjective (a, 0)
        have h0 : p.2 = 0 := congrArg Prod.snd hp
        simp only at ha
        rw [← hp, ← comp_apply (f := e) (g := Q), heQ] at ha
        obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 ha
        refine ⟨g, ?_⟩
        have hg' : g • y = Ψ.symm (p.1, Real.exp p.2) := hg
        rw [hg', Ψ.apply_symm_apply, h0, Real.exp_zero]
      · rintro ⟨g, hg⟩
        refine ⟨(Q ((Ψ (g • y)).1, 0)).1, ?_⟩
        show e (Q ((Ψ (g • y)).1, 0)) = q y
        rw [← comp_apply (f := e) (g := Q), heQ]
        refine (congrArg q (Ψ.injective ?_)).trans (hq.map_smul g)
        rw [Ψ.apply_symm_apply, Real.exp_zero, ← hg]
    have hlevel : ∀ x y, (Ψ x).2 = (Ψ y).2 → q y ∈ Tᶜ → q x ∈ Tᶜ := fun x y hxy hy hx => by
      obtain ⟨g, hg⟩ := (hT x).1 hx
      refine hy ((hT y).2 ⟨g, ?_⟩)
      by_cases hgK : g ∈ K
      · rw [hgK, ← hxy, ← hgK, hg]
      · rw [hKd g hgK, ← hxy, ← hKd g hgK, hg]
    obtain ⟨y, hy⟩ := hq.surjective (z : H)
    have hyT : q y ∈ Tᶜ := hy ▸ z.2
    refine ⟨(injective_iff_map_eq_one _).2 fun γ hγ => ?_, ?_⟩
    · obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
      have hcov := hq.isCoveringMap
      let δ' : C(unitInterval, H) := ⟨fun t => δ t, by fun_prop⟩
      have h0 : δ' 0 = q y := (congrArg Subtype.val δ.source).trans hy.symm
      set L := hcov.liftPath δ' y h0
      have hL : ∀ t, q (L t) = δ t := congr_fun (hcov.liftPath_lifts δ' y h0)
      have hL0 : L 0 = y := hcov.liftPath_zero δ' y h0
      have hL1 : L 1 = y := by
        have h := congrArg Subtype.val (congr_fun (hcov.monodromy_refl (x := (z : H))) ⟨y, hy⟩)
        rw [show Path.Homotopic.Quotient.refl (z : H) =
          FundamentalGroup.map jmap z (Path.Homotopic.Quotient.mk δ) from hγ.symm] at h
        exact h
      have hpre : ∀ (s t : unitInterval), q (Ψ.symm
          ((1 - (s : ℝ)) • Ψ (L t) + (s : ℝ) • Ψ y)) ∈ Tᶜ := by
        intro s t
        have hc : Continuous fun u => (Ψ (L u)).2 := by fun_prop
        have hmem : (1 - (s : ℝ)) * (Ψ (L t)).2 + (s : ℝ) * (Ψ y).2 ∈
            range fun u => (Ψ (L u)).2 := by
          have hconn := (isPreconnected_range hc).ordConnected.uIcc_subset
            (mem_range_self t) (mem_range_self (0 : unitInterval))
          refine hconn ?_
          rw [hL0, ← segment_eq_uIcc]
          exact ⟨1 - s, s, by linarith [s.2.2], s.2.1, by ring, rfl⟩
        obtain ⟨u, hu⟩ := hmem
        refine hlevel _ (L u) ?_ (hL u ▸ (δ u).2)
        simp only at hu
        rw [Ψ.apply_symm_apply, hu]
        simp
      refine Path.Homotopic.Quotient.eq.2 ⟨
        { toFun := fun p => ⟨q (Ψ.symm ((1 - (p.1 : ℝ)) • Ψ (L p.2) + (p.1 : ℝ) • Ψ y)),
            hpre p.1 p.2⟩
          continuous_toFun := Continuous.subtype_mk (hcov.continuous.comp (by fun_prop)) _
          map_zero_left := fun t => Subtype.ext (by simp [hL])
          map_one_left := fun t => Subtype.ext (by simp [hy])
          prop' := fun s t ht => Subtype.ext ?_ }⟩
      rcases ht with rfl | rfl
      · simp [hL0, ← add_smul, hy]
      · simp [hL1, ← add_smul, hy]
    · refine finiteIndex_range_map_of_lifts hq jmap (y := y) hy K fun g hg => ?_
      obtain ⟨i, j, τ, hτ⟩ := hline y g hg
      have hmem : ∀ t, q (τ t) ∈ Tᶜ := fun t => hlevel _ y (by rw [hτ]; simp) hyT
      exact ⟨{ toFun := fun t => ⟨q (τ t), hmem t⟩
               continuous_toFun := Continuous.subtype_mk
                 (hq.isCoveringMap.continuous.comp τ.continuous) _
               source' := Subtype.ext (by simp [hy])
               target' := Subtype.ext (by simp [hq.map_smul, hy]) }, τ, fun t => rfl⟩

omit [SimplyConnectedSpace Y] in
/-- **An injective torus.**  If the group only translates by integers inside the band `|h| < 1`,
the plane `h = 0` covers a collared torus whose loops do not die in the quotient. -/
theorem exists_injective_torus_of_coordinates (hq : IsQuotientCoveringMap q G)
    (Ψ : Y ≃ₜ (ℝ × ℝ) × ℝ)
    (hd : ∀ g : G, ∀ x, |(Ψ x).2| < 1 → |(Ψ (g • x)).2| < 1 →
      ∃ i j : ℤ, ∀ y, Ψ (g • y) = Ψ y + (((i : ℝ), (j : ℝ)), 0))
    (hint : ∀ i j : ℤ, ∃ g : G, ∀ x, Ψ (g • x) = Ψ x + (((i : ℝ), (j : ℝ)), 0)) :
    ∃ (e : Canon.Torus × ℝ → H) (he : IsOpenEmbedding e), ∀ a, Injective
      (FundamentalGroup.map (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ :
        C(Canon.Torus, H)) a) := by
  let σ : ℝ → ℝ := fun r => Homeomorph.unitBall r
  have hσ : IsOpenEmbedding σ :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding
  have habs : ∀ {h : ℝ}, h ∈ range σ → |h| < 1 := by
    rintro _ ⟨r, rfl⟩
    simpa [σ] using mem_ball_zero_iff.1 (Homeomorph.unitBall r).2
  obtain ⟨e, he, heQ⟩ := exists_collar_of_coordinates hq Ψ hσ
    (fun g x hx hgx => by
      obtain ⟨i, j, hij⟩ := hd g x (habs hx) (habs hgx)
      exact ⟨i, j, hij x⟩) hint
  have he0 : ∀ p : ℝ × ℝ, e ((circleProj p.1, circleProj p.2), 0) = q (Ψ.symm (p, 0)) := fun p =>
    (heQ (p, 0)).trans (by simp [σ])
  refine ⟨e, he, fun a => ?_⟩
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨p₀, hp₀⟩ :=
    (isOpenQuotientMap_circleProj.prodMap isOpenQuotientMap_circleProj).surjective a
  let y₀ := Ψ.symm (p₀, 0)
  have hy₀ : q y₀ = e (a, 0) := by rw [← hp₀]; exact (he0 p₀).symm
  have hcov := hq.isCoveringMap
  let δ' : C(unitInterval, H) :=
    ⟨fun t => e (δ t, 0), he.continuous.comp (δ.continuous.prodMk continuous_const)⟩
  have h0 : δ' 0 = q y₀ := by simp [δ', hy₀]
  set L := hcov.liftPath δ' y₀ h0
  have hL : ∀ t, q (L t) = e (δ t, 0) := congr_fun (hcov.liftPath_lifts δ' y₀ h0)
  have hL0 : L 0 = y₀ := hcov.liftPath_zero δ' y₀ h0
  have hL1 : L 1 = y₀ := by
    have h := congrArg Subtype.val
      (congr_fun (hcov.monodromy_refl (x := e (a, 0))) ⟨y₀, hy₀⟩)
    rw [show Path.Homotopic.Quotient.refl (e (a, 0)) =
      FundamentalGroup.map (⟨fun t => e (t, 0), he.continuous.comp (by fun_prop)⟩ :
        C(Canon.Torus, H)) a (Path.Homotopic.Quotient.mk δ) from hγ.symm] at h
    exact h
  -- a lift that is near the plane is in it
  have hnear : ∀ t, |(Ψ (L t)).2| < 1 →
      (Ψ (L t)).2 = 0 ∧ (circleProj (Ψ (L t)).1.1, circleProj (Ψ (L t)).1.2) = δ t := by
    intro t ht
    obtain ⟨p, hp⟩ :=
      (isOpenQuotientMap_circleProj.prodMap isOpenQuotientMap_circleProj).surjective (δ t)
    have hq' : q (L t) = q (Ψ.symm (p, 0)) := by rw [hL, ← hp]; exact he0 p
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 hq'
    have hg' : g • Ψ.symm (p, 0) = L t := hg
    obtain ⟨i, j, hij⟩ := hd g (Ψ.symm (p, 0)) (by simp) (by rwa [hg'])
    have h := hij (Ψ.symm (p, 0))
    rw [hg', Ψ.apply_symm_apply] at h
    refine ⟨by simp [h], ?_⟩
    rw [← hp]
    exact Prod.ext (circleProj_eq_iff.2 ⟨i, by simp [h]⟩) (circleProj_eq_iff.2 ⟨j, by simp [h]⟩)
  have hlevel : ∀ t, (Ψ (L t)).2 = 0 := by
    have hc : Continuous fun t => (Ψ (L t)).2 := by fun_prop
    have hopen : IsOpen {t | (Ψ (L t)).2 = 0} := by
      have : {t | (Ψ (L t)).2 = 0} = {t | |(Ψ (L t)).2| < 1} :=
        Set.ext fun t => ⟨fun h => by simp_all, fun h => (hnear t h).1⟩
      rw [this]
      exact isOpen_lt (by fun_prop) continuous_const
    exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨isClosed_eq hc continuous_const, hopen⟩
      ⟨0, show (Ψ (L 0)).2 = 0 by simp [hL0, y₀]⟩)
  have hproj : ∀ t, (circleProj (Ψ (L t)).1.1, circleProj (Ψ (L t)).1.2) = δ t := fun t =>
    (hnear t (by simp [hlevel t])).2
  have hκ : Continuous (Prod.map circleProj circleProj) :=
    continuous_circleProj.prodMap continuous_circleProj
  refine Path.Homotopic.Quotient.eq.2 ⟨
    { toFun := fun p =>
        Prod.map circleProj circleProj ((1 - (p.1 : ℝ)) • (Ψ (L p.2)).1 + (p.1 : ℝ) • p₀)
      continuous_toFun := hκ.comp (by fun_prop)
      map_zero_left := fun t => by
        show Prod.map circleProj circleProj ((1 - (0 : ℝ)) • (Ψ (L t)).1 + (0 : ℝ) • p₀) = δ t
        simp [Prod.map, hproj]
      map_one_left := fun t => by
        show Prod.map circleProj circleProj ((1 - (1 : ℝ)) • (Ψ (L t)).1 + (1 : ℝ) • p₀) = a
        simp [hp₀]
      prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · simp [hL0, y₀, ← add_smul, hp₀]
  · simp [hL1, y₀, ← add_smul, hp₀]

end Geometrisation
