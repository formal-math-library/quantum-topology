import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleHandles
import Canon.Other.Proofs.Manifold.ProductOrientation

/-!
# Spin structures across the middle handles

Off the attaching circles the orbits carry the frames of the lower level to those of the upper
one through positive frames completed by the backward velocity, which descends. So the restrictions
of a spin structure of the filling agree on a curve of frames and on its climb.

## Main results

* `Canon.Bordism.MiddleHandles.monodromy_climb`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Bordism.MiddleHandles

variable {M N N' : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier} {ι' : N'.carrier → W.carrier}
  (H : W.MiddleHandles f a b ι ι')

/-- The exterior of the attaching circles is open. -/
theorem isOpen_exterior : IsOpen (⋃ j, coreCircle (H.tube j))ᶜ := by
  refine @IsClosed.isOpen_compl _ _ _ ?_
  refine isClosed_iUnion_of_finite fun j => (isCompact_range ?_).isClosed
  exact (H.gluing.link.tube j).isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Velocities and frames of the exterior as tangent vectors of the product with the line. -/
private def liftVectors (e : PositiveFrames N.orientation 3) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) × ℝ :=
  Fin.snoc (fun i => ((e.1 i).2, (0 : ℝ))) ((0 : EuclideanSpace ℝ (Fin 3)), (-1 : ℝ))

/-- The orbit maps lifted vectors to frames of the filling. -/
private def orbitTuple (q : ℝ × PositiveFrames N.orientation 3) :
    Fin 4 → TangentBundle (collarModel 3) W.carrier :=
  fun k => tangentMap ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) H.orbit
    ⟨(PositiveFrames.foot N.orientation 3 q.2, q.1), liftVectors q.2 k⟩

variable {H}

/-- The first vectors of an orbit tuple are moved by the orbit map at the fixed height. -/
private theorem orbitTuple_castSucc {t : ℝ} {e : PositiveFrames N.orientation 3}
    (ht : t ∈ Ioo H.lo H.hi) (hoff : PositiveFrames.foot N.orientation 3 e ∉
      ⋃ j, coreCircle (H.tube j)) (i : Fin 3) :
    H.orbitTuple (t, e) i.castSucc =
      tangentMap (𝓡 3) (collarModel 3) (fun x => H.orbit (x, t)) (e.1 i) := by
  have hfoot : (e.1 i).proj = PositiveFrames.foot N.orientation 3 e := by
    obtain ⟨x, -, hx, -⟩ := e.2
    exact (hx i).trans (hx 0).symm
  have hg : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (fun x : N.carrier => (x, t)) (e.1 i).proj :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have ho := (H.orbit_isLocalDiffeomorphAt _ hoff t ht).mdifferentiableAt (by simp)
  rw [show (fun x => H.orbit (x, t)) = H.orbit ∘ fun x => (x, t) from rfl,
    tangentMap_comp_at _ (by rw [hfoot]; exact ho) hg, tangentMap_prod_left]
  refine congrArg (tangentMap ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) H.orbit)
    (TotalSpace.ext ?_ (heq_of_eq ?_))
  · exact Prod.ext hfoot.symm rfl
  · simp [liftVectors]
    rfl

/-- Along an orbit the completed frame descends. -/
private theorem differential_orbitTuple_last (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    {t : ℝ} {e : PositiveFrames N.orientation 3} (ht : t ∈ Ioo H.lo H.hi)
    (hoff : PositiveFrames.foot N.orientation 3 e ∉ ⋃ j, coreCircle (H.tube j)) :
    differential (collarModel 3) 𝓘(ℝ, ℝ) f (H.orbitTuple (t, e) (Fin.last 3)).proj
      (H.orbitTuple (t, e) (Fin.last 3)).2 < 0 := by
  set p := (PositiveFrames.foot N.orientation 3 e, t)
  have ho := (H.orbit_isLocalDiffeomorphAt _ hoff t ht).mdifferentiableAt (by simp)
  have hev : f ∘ H.orbit =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [(H.isOpen_exterior.prod isOpen_Ioo).mem_nhds
      (show p ∈ (⋃ j, coreCircle (H.tube j))ᶜ ×ˢ Ioo H.lo H.hi from ⟨hoff, ht⟩)] with q hq
    exact H.orbit_height q.1 hq.1 q.2 hq.2
  have hd : differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ H.orbit) p =
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ :=
    hev.mfderiv_eq.trans mfderiv_snd
  have hc : differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ H.orbit) p =
      (differential (collarModel 3) 𝓘(ℝ, ℝ) f (H.orbit p)).comp
        (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) H.orbit p) :=
    differential_comp (hf.mdifferentiableAt (by simp)) ho
  have hl : liftVectors e (Fin.last 3) = ((0 : EuclideanSpace ℝ (Fin 3)), (-1 : ℝ)) :=
    Fin.snoc_last (α := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3) × ℝ) _ _
  have := congrArg (fun L => L ((0 : EuclideanSpace ℝ (Fin 3)), (-1 : ℝ))) (hc.symm.trans hd)
  show differential (collarModel 3) 𝓘(ℝ, ℝ) f (H.orbit p)
    (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) H.orbit p (liftVectors e (Fin.last 3))) < 0
  rw [hl]
  exact this.trans_lt (neg_one_lt_zero)

/-- The completed frames along an orbit stay positive. -/
private theorem isPositiveTangentFrame_orbitTuple (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hl : W.IsRegularLevel f a ι) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b)
    {e : PositiveFrames N.orientation 3}
    (hoff : PositiveFrames.foot N.orientation 3 e ∉ ⋃ j, coreCircle (H.tube j)) :
    IsPositiveTangentFrame W.orientation (H.orbitTuple (t, e)) := by
  set x := PositiveFrames.foot N.orientation 3 e with hx
  have hIoo : ∀ u ∈ Icc a b, u ∈ Ioo H.lo H.hi := fun u hu =>
    ⟨H.lo_lt.trans_le hu.1, hu.2.trans_lt H.lt_hi⟩
  have hev : (fun y => H.orbit (y, a)) =ᶠ[𝓝 x] ι := by
    filter_upwards [H.isOpen_exterior.mem_nhds hoff] with y hy
    exact H.orbit_start y hy
  have hproj : ∀ u k, (H.orbitTuple (u, e) k).proj = H.orbit (x, u) := fun _ _ => rfl
  have hbase : IsPositiveTangentFrame W.orientation (H.orbitTuple (a, e)) := by
    obtain ⟨y, h3, hy, hp⟩ := e.2
    obtain rfl : x = y := hy 0
    convert hl.oriented x e.1 (H.orbitTuple (a, e) (Fin.last 3)) hy ⟨x, h3, hy, hp⟩
      ((hproj _ _).trans (H.orbit_start x hoff))
      (differential_orbitTuple_last hf (hIoo a (left_mem_Icc.2 hab)) hoff) using 1
    funext k
    refine Fin.lastCases (Fin.snoc_last (α := fun _ : Fin 4 =>
      TangentBundle (collarModel 3) W.carrier) _ _).symm (fun i => ?_) k
    rw [Fin.snoc_castSucc, orbitTuple_castSucc (hIoo a (left_mem_Icc.2 hab)) hoff]
    have hev' : (fun y => H.orbit (y, a)) =ᶠ[𝓝 (e.1 i).proj] ι := by rw [hy i]; exact hev
    exact TotalSpace.ext hev'.eq_of_nhds (heq_of_eq (DFunLike.congr_fun hev'.mfderiv_eq _))
  set oN := N.orientation.prod ManifoldOrientation.real
  let S : Set (N.carrier × ℝ) := {x} ×ˢ Icc a b
  have hS : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_Icc
  have hsm : ∀ p ∈ S, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ H.orbit p :=
    fun p hp => by
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨hp1, hp2⟩ := hp
      rw [mem_singleton_iff] at hp1
      subst hp1
      exact H.orbit_isLocalDiffeomorphAt _ hoff _ (hIoo _ hp2)
  have hb : ∀ p ∈ S,
      Bijective (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) H.orbit p) :=
    fun p hp => bijective_differential (hsm p hp) (by simp)
  obtain ⟨o₀, ho₀, hpres⟩ : ∃ o₀ : ManifoldOrientation ((𝓡 3).prod 𝓘(ℝ, ℝ)) (N.carrier × ℝ),
      (o₀.orient (x, t) = o₀.orient (x, a)) ∧
        PreservesOrientationAt o₀ W.orientation H.orbit (x, a) := by
    rcases preservesOrientationAt_or_neg (o := oN) (o' := W.orientation)
      (hb (x, a) ⟨rfl, left_mem_Icc.2 hab⟩) with h | h
    · exact ⟨oN, rfl, h⟩
    · exact ⟨-oN, rfl, preservesOrientationAt_neg_left_iff.2 h⟩
  have ht' := hpres.of_isPreconnected hS (fun p hp => (hsm p hp).contMDiffAt.of_le (by simp)) hb
    (mk_mem_prod (mem_singleton x) (left_mem_Icc.2 hab) : (x, a) ∈ S) (y := (x, t))
    (mk_mem_prod (mem_singleton x) ht)
  obtain ⟨y, h4, hy, hp⟩ := hbase
  obtain rfl : H.orbit (x, a) = y := (hproj a 0).symm.trans (hy 0)
  refine ⟨H.orbit (x, t), h4, fun k => rfl, ?_⟩
  obtain ⟨h5, hA⟩ := hpres
  obtain ⟨h5', hA'⟩ := ht'
  let u : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)) → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun i => liftVectors e (Fin.cast (h5.symm.trans h4) i)
  have h1 : IsPositiveFrame (o₀.orient (x, a)) u := (hA u).2 hp
  rw [← ho₀] at h1
  exact (hA' u).1 h1

/-- The frames of the exterior are carried continuously. -/
private theorem continuous_orbitTuple :
    ContinuousOn H.orbitTuple (Ioo H.lo H.hi ×ˢ
      {e | PositiveFrames.foot N.orientation 3 e ∉ ⋃ j, coreCircle (H.tube j)}) := by
  set U : Set (N.carrier × ℝ) := (⋃ j, coreCircle (H.tube j))ᶜ ×ˢ Ioo H.lo H.hi
  have hU : IsOpen U := H.isOpen_exterior.prod isOpen_Ioo
  have hdiff : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ H.orbit U := fun p hp =>
    (H.orbit_isLocalDiffeomorphAt p.1 hp.1 p.2 hp.2).contMDiffAt.contMDiffWithinAt
  have htan : ContinuousOn (tangentMap ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) H.orbit)
      (TotalSpace.proj ⁻¹' U) := by
    refine (hdiff.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn v.proj hv)
      ((hdiff.contMDiffAt (hU.mem_nhds hv)).mdifferentiableAt (by simp))).symm
  have hp : Continuous (equivTangentBundleProd (𝓡 3) N.carrier 𝓘(ℝ, ℝ) ℝ).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have hline : ∀ r : ℝ, Continuous fun u : ℝ => (⟨u, r⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := fun r =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  refine continuousOn_pi.2 fun k => htan.comp (Continuous.continuousOn ?_) fun q hq => ⟨hq.2, hq.1⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · refine (hp.comp ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)) (n := 0)
      (IB := 𝓡 3)).continuous.comp (PositiveFrames.foot _ 3).continuous).comp
        continuous_snd).prodMk ((hline (-1)).comp continuous_fst))).congr fun q => ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    simp [liftVectors]
    rfl
  · refine (hp.comp ((((continuous_apply i).comp continuous_subtype_val).comp
      continuous_snd).prodMk ((hline 0).comp continuous_fst))).congr fun q => ?_
    obtain ⟨y, -, hy, -⟩ := q.2.2
    refine TotalSpace.ext (Prod.ext ((hy i).trans (hy 0).symm) rfl) (heq_of_eq ?_)
    simp [liftVectors]
    rfl

/-- A curve of frames off the attaching circles and its climb have the same monodromy for the
restrictions to the two levels. -/
theorem monodromy_climb (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hl : W.IsRegularLevel f a ι) (hl' : W.IsRegularLevel f b ι') (hab : a ≤ b)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    {s' : ManifoldSpinStructure N'.orientation 3} (hs : W.RestrictsTo τ f ι s)
    (hs' : W.RestrictsTo τ f ι' s') (γ : C(Circle, PositiveFrames N.orientation 3))
    (hoff : ∀ z, PositiveFrames.foot N.orientation 3 (γ z) ∉ ⋃ j, coreCircle (H.tube j))
    (γ' : C(Circle, PositiveFrames N'.orientation 3))
    (hγ' : ∀ z i, (γ' z).1 i = tangentMap (𝓡 3) (𝓡 3) H.climb ((γ z).1 i)) :
    s'.monodromy (closedCurveClass γ') = s.monodromy (closedCurveClass γ) := by
  have hIoo : ∀ u ∈ Icc a b, u ∈ Ioo H.lo H.hi := fun u hu =>
    ⟨H.lo_lt.trans_le hu.1, hu.2.trans_lt H.lt_hi⟩
  let h : unitInterval → ℝ := fun u => a + (u : ℝ) * (b - a)
  have hh : ∀ u, h u ∈ Icc a b := fun u =>
    ⟨le_add_of_nonneg_right (mul_nonneg u.2.1 (sub_nonneg.2 hab)), by
      have := mul_le_of_le_one_left (sub_nonneg.2 hab) u.2.2
      linarith⟩
  have hpos : ∀ q : unitInterval × Circle,
      IsPositiveTangentFrame W.orientation (H.orbitTuple (h q.1, γ q.2)) :=
    fun q => isPositiveTangentFrame_orbitTuple hf hl hab (hh q.1) (hoff q.2)
  let F : C(unitInterval × Circle, PositiveFrames W.orientation 4) :=
    ⟨fun q => ⟨_, hpos q⟩, (continuous_orbitTuple.comp_continuous
      (by fun_prop : Continuous fun q : unitInterval × Circle => (h q.1, γ q.2))
      fun q => ⟨hIoo _ (hh q.1), hoff q.2⟩).subtype_mk hpos⟩
  let δ : unitInterval → C(Circle, PositiveFrames W.orientation 4) := fun u =>
    F.comp ⟨fun z => (u, z), by fun_prop⟩
  have hd : ∀ u z, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((δ u z).1 (Fin.last 3)).proj
      ((δ u z).1 (Fin.last 3)).2 < 0 := fun u z =>
    differential_orbitTuple_last hf (hIoo _ (hh u)) (hoff z)
  have hproj : ∀ z i, ((γ z).1 i).proj = PositiveFrames.foot N.orientation 3 (γ z) := fun z i => by
    obtain ⟨y, -, hy, -⟩ := (γ z).2
    exact (hy i).trans (hy 0).symm
  have hcs : ∀ u z i, (δ u z).1 (Fin.castSucc i) =
      tangentMap (𝓡 3) (collarModel 3) (fun x => H.orbit (x, h u)) ((γ z).1 i) := fun u z i =>
    orbitTuple_castSucc (hIoo _ (hh u)) (hoff z) i
  have hcongr : ∀ {g g' : N.carrier → W.carrier} (v : TangentBundle (𝓡 3) N.carrier),
      g =ᶠ[𝓝 v.proj] g' →
        tangentMap (𝓡 3) (collarModel 3) g v = tangentMap (𝓡 3) (collarModel 3) g' v :=
    fun v he => TotalSpace.ext he.eq_of_nhds (heq_of_eq (DFunLike.congr_fun he.mfderiv_eq _))
  have h0 : ∀ z i, (δ 0 z).1 (Fin.castSucc i) =
      tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 i) := fun z i => by
    rw [hcs]
    refine hcongr _ ?_
    filter_upwards [H.isOpen_exterior.mem_nhds
      (show ((γ z).1 i).proj ∈ _ from (hproj z i).symm ▸ hoff z)] with y hy
    simpa [h] using H.orbit_start y hy
  have h1 : ∀ z i, (δ 1 z).1 (Fin.castSucc i) =
      tangentMap (𝓡 3) (collarModel 3) ι' ((γ' z).1 i) := fun z i => by
    have hmem : ((γ z).1 i).proj ∈ (⋃ j, coreCircle (H.tube j))ᶜ := (hproj z i).symm ▸ hoff z
    have hclimb := (H.gluing.contMDiffOn.contMDiffAt
      (H.isOpen_exterior.mem_nhds hmem)).mdifferentiableAt (by simp)
    rw [hcs, hγ', ← tangentMap_comp_at _ (hl'.contMDiff.mdifferentiableAt (by simp)) hclimb]
    refine hcongr _ ?_
    filter_upwards [H.isOpen_exterior.mem_nhds hmem] with y hy
    simpa [h] using (H.climb_eq y hy).symm
  rw [← hs γ (δ 0) h0 (hd 0), ← hs' γ' (δ 1) h1 (hd 1)]
  exact congrArg _ (closedCurveClass_eq_of_homotopic
    ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩).symm

end Canon.Bordism.MiddleHandles

end
