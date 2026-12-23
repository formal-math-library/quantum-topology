import Canon.Bridge.Proofs.CGP.Torsion.Phase.Charge

/-!
# The charges of one Euler structure

If the smooth Euler structure of a field is presented by a charge on a framed link of the 3-sphere,
the charges of the opposite field on a reading of the tube in space are determined up to twice the
image of the linking matrix. This holds for every reading which keeps the knot of the Chern class
off the point at infinity, and a reading can keep two knots off it. So any two charges of one
structure can be compared.

## Main results

* `Published3.Links.ChargeUnique.exists_avoiding`: a reading that keeps two knots in space.
* `Published3.Links.ChargeUnique.exists_knot_forall_hasCharge`: the charges of the opposite field.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Canon Canon.FieldDegree Matrix Manifold3.IsChargeStructure
  CGP.IsQuadraticLinkingValue
open Canon.Link.IsSurgeryGluing (coordField)
open Knot (spherePole stereoInv_ne_spherePole)

namespace Published3.Links.ChargeUnique

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The new solid tori of a surgery are determined by the map of the exterior. -/
theorem solid_eq {o : ManifoldOrientation (𝓡 3) M} {L : Canon.Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ σ' : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L.IsSurgeryGluing o τ ψ σ') : σ = σ' := by
  have := g.t2Space
  funext i
  refine Continuous.ext_on (dense_univ.prod (dense_compl_singleton (0 : ℂ)))
    (g.isTubeSystem_solid.isLocalDiffeomorph i).contMDiff.continuous
    (g'.isTubeSystem_solid.isLocalDiffeomorph i).contMDiff.continuous ?_
  rintro ⟨t, z⟩ ⟨-, hz : z ≠ 0⟩
  rw [← norm_mul_unitPoint_arg z, g.gluing _ _ _ _ (norm_pos_iff.2 hz),
    g'.gluing _ _ _ _ (norm_pos_iff.2 hz)]

/-- An open set has a point off a knot with a tube. -/
theorem exists_mem_forall_ne {l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (V : Knot.Tube l) {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ p ∈ U, ∀ t, l 0 t ≠ p := by
  obtain ⟨x, hx⟩ := hne
  by_cases hl : ∃ t, l 0 t = x
  · obtain ⟨t, rfl⟩ := hl
    have hcont : Continuous fun s : ℝ => V 0 (t, (s : ℂ)) :=
      (V.continuous 0).comp (continuous_const.prodMk Complex.continuous_ofReal)
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) 0 (by simpa [V.core] using hx)
    refine ⟨V 0 (t, ((ε / 2 : ℝ) : ℂ)), hεU (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith),
      fun u e => ?_⟩
    rw [← V.core] at e
    exact (Complex.ofReal_ne_zero.2 (by positivity)) (V.disc_eq_of_apply_eq e).symm
  · exact ⟨x, hx, fun t e => hl ⟨t, e⟩⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L}

/-- A reading of a tube in space can keep two knots with tubes off the point at infinity. -/
theorem exists_avoiding (Tb : Knot.Tube L)
    {l l' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (V : Knot.Tube l)
    (V' : Knot.Tube l') : ∃ S : Tb.SpaceReading, (∀ t, l 0 t ≠ S.toDiffeo.symm spherePole) ∧
      ∀ t, l' 0 t ≠ S.toDiffeo.symm spherePole := by
  let T₂ := Tb.scale 2 two_ne_zero
  have hne : T₂.closedTubeᶜ.Nonempty := by
    rcases n.eq_zero_or_pos with rfl | hn
    · refine ⟨spherePole, fun h => ?_⟩
      obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · exact ⟨T₂ ⟨0, hn⟩ (0, 2), fun h => by
        rw [T₂.apply_mem_closedTube_iff] at h
        norm_num at h⟩
  obtain ⟨p₁, hp₁, hl⟩ := exists_mem_forall_ne V T₂.isClosed_closedTube.isOpen_compl hne
  obtain ⟨p, ⟨hpU, hp⟩, hl'⟩ := exists_mem_forall_ne V'
    (T₂.isClosed_closedTube.isOpen_compl.inter l.isClosed_carrier.isOpen_compl)
    ⟨p₁, hp₁, fun h => by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 h
      exact hl t (by rw [← e, Subsingleton.elim i 0])⟩
  obtain ⟨S, hS⟩ := Tb.exists_spaceReading_pole p fun i q hq e => hpU <| by
    refine mem_iUnion.2 ⟨i, (q.1, (1 / 2 : ℂ) * q.2), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul]
      norm_num
      linarith
    · show Tb i (q.1, ((2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * q.2)) = p
      rw [← e]
      congr 2
      push_cast
      ring
  have hSp : S.toDiffeo.symm spherePole = p := by rw [← hS, Diffeomorph.symm_apply_apply]
  exact ⟨S, fun t e => hp (mem_iUnion.2 ⟨0, t, e.trans hSp⟩), fun t e => hl' t (e.trans hSp)⟩

/-- If the structure of `-v` is presented by the charge `k`, then on every reading of the tube in
space that keeps a certain knot off the point at infinity the charges `kv` of `v` satisfy
`k = 2 - kv` up to twice the image of the linking matrix. -/
theorem exists_knot_forall_hasCharge [ConnectedSpace M] {oN : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : Fin n → ℤ}
    (v : Canon.NonsingularVectorField 3 M)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -v x)
    (h : Manifold3.IsChargeStructure oN Tb φ k (SmoothEulerStructure.mk (fun x => -v x) hv)) :
    ∃ (l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (_ : Knot.Tube l),
      ∀ S : Tb.SpaceReading, (∀ t, l 0 t ≠ S.toDiffeo.symm spherePole) →
        ∀ (σ : Fin S.link.numComponents → ℝ × ℂ → M) (kv : Fin S.link.numComponents → ℤ),
          S.link.toLink.HasCharge oN.toOther S.tube (φ ∘ S.toDiffeo.symm) σ v kv →
            ∃ d : Fin n → ℤ,
              ∀ j, k j = 2 - kv (S.index j) + 2 * (framedLinkingMatrix Tb *ᵥ d) j := by
  obtain ⟨hmap, -, u, K, T', u₀, u₁, G, hG, ⟨l, V, hchern, hlk⟩, hdir, hu₀, hu₁, hglue, hmk⟩ := h
  have hu : IsRelativeOn (range fun j => collar Tb j 1) Tb.exterior u := by
    obtain ⟨-, ⟨_, huu', -⟩, -⟩ := hchern
    exact huu'.1
  have hu₁r : ∀ j, IsRelativeOn {innerCollar T' j} (solidTorus T' j) u₁ := fun j => by
    obtain ⟨-, -, -, -, -, ⟨_, huu', -⟩, -⟩ := hu₁ j
    exact huu'.1
  refine ⟨l, V, fun S hp σ kv hkv => ?_⟩
  obtain ⟨s, hs, g⟩ := S.exists_isSurgeryGluing hmap hdir
  have hsign := S.tubeSign_eq_one hmap.2.1
  have := g.t2Space
  obtain rfl := solid_eq hkv.1 g
  obtain ⟨-, va, w, C, hC, hva, hcf, hkva⟩ := id hkv
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hρ : Knot.Tube.SpaceReading.rimVec (-1) 0 ≠ 0 :=
    Knot.Tube.SpaceReading.rimVec_ne_zero (by norm_num)
  have hρG : Canon.FieldDegree.vec (1 / (2 * π)) 0 ≠ 0 := fun h => by
    simp [Canon.FieldDegree.vec_eq_zero, Real.pi_ne_zero] at h
  have hu1 := S.tube_of_seam g hs hu₀ hglue
  obtain ⟨X, hGX, hXrim, hXdeg, hXdisc⟩ := S.exists_seamField g hs hu hu₀ hglue hG
  -- the two fields are homotopic off the point at infinity
  set A : Set M := {(φ ∘ S.toDiffeo.symm) spherePole}ᶜ
  have hhom : AreHomotopicOn A X.toFun fun x => -va x :=
    ((hGX.mono (subset_univ _)).symm.trans (areHomotopicOn_of_mk_eq hmk _)).trans
      (hva.areHomotopicOn _).neg
  have hpull : (pullVector ((φ ∘ S.toDiffeo.symm) ∘ toSphereThree) fun x => -va x) =
      fun y => -pullVector ((φ ∘ S.toDiffeo.symm) ∘ toSphereThree) (fun x => va x) y :=
    funext fun y => map_neg (differential (𝓡 3) (𝓡 3) _ y).inverse (va _)
  have hvarim : g.IsRimConstant hr (pullVector ((φ ∘ S.toDiffeo.symm) ∘ toSphereThree)
      fun x => -va x) axis := by
    have hr' := hcf.isRimConstant g hsign hr (by norm_num)
    refine ⟨fun i a => ?_, fun j a => ?_⟩
    · rw [hpull]
      show -pullVector _ _ _ = _
      rw [hr'.1, (isFrame_twisted (g.isFrame_longFrame i hr)).map_neg, neg_neg]
    · rw [hpull]
      show -pullVector _ _ _ = _
      rw [hr'.2, (g.isFrame_merFrame j hr).map_neg, neg_neg]
  obtain ⟨d, hd⟩ := g.exists_balance_sub hr hhom (fun i z _ => g.solid_ne_pole i _)
    (fun j t => g.solid_ne_pole j _) hρG axis_ne_zero hXrim hvarim
  obtain ⟨ε, hε⟩ := S.exists_exteriorChain
  refine ⟨fun j => -(ε (S.index j) * d (S.index j)), fun j => ?_⟩
  set c : Fin S.link.numComponents → ℤ := fun m => ε m * S.link.linkingMatrix (S.index j) m
  obtain ⟨S₀, hS₀, hS₀b⟩ := hε (S.index j)
  obtain ⟨Sc, hSc, hScb, hbu⟩ :=
    S.exists_hasBalance_of_hasChernClassOn g hs hlk hp hchern hu1 j c hS₀ hS₀b
  have hScC : Sc ∈ chainsWithin S.link.toLink.complement 2 :=
    chainsWithin_mono S.spaceExterior_subset_complement hSc
  have hScA : Sc ∈ chainsWithin (g.spaceDomain A) 2 :=
    chainsWithin_mono (show S.spaceExterior ⊆ g.spaceDomain A from fun y hy =>
      ⟨S.spaceExterior_subset_complement hy,
      fun e => stereoInv_ne_spherePole y (by
        rw [← Knot.toSphereThree_eq_stereoInv]
        exact g.exterior_injective
          (fun hm => S.spaceExterior_subset_complement hy
            (toSphereThree_injective.mem_set_image.1 hm))
          (fun ⟨x, _, e'⟩ => stereoInv_ne_spherePole x
            ((congrFun Knot.toSphereThree_eq_stereoInv x).symm.trans e')) e)⟩) hSc
  have hbX := Link.IsSurgeryGluing.HasBalance.of_sub g (S.index j) c hr (S.continuousOn_read hu.1)
    ((g.continuousOn_pullVector X.continuous_toFun).mono S.spaceExterior_subset_complement) hSc
    hρ hρG (hXdeg (S.index j) c Sc hSc hScb) hbu
  have hbv := g.hasBalance_neg (S.index j) c hr neg_axis_ne_zero
    (hcf.hasBalance g hsign hC (S.index j) c hr (by norm_num) hScC hScb)
  rw [← hpull, neg_neg, ← hkva] at hbv
  -- the degrees on the disc
  obtain ⟨W₁, hW₁, hW₁e⟩ := S.exists_discMap g j (hu₁r j).1 (hu₁r j).2.1
  obtain ⟨WX, -, hWXe⟩ := S.exists_discMap g j X.continuous_toFun.continuousOn
    fun x _ => X.ne_zero x
  obtain ⟨Wv, hWv, hWve⟩ := S.exists_discMap g j va.continuous_toFun.continuousOn
    fun x _ => va.ne_zero x
  let Wn : C(ℂ, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => -Wv z, Wv.continuous.neg⟩
  have hdX := hXdisc j W₁ WX 1 hW₁ hW₁e hWXe
    (S.hasOutDegree_distinguished g j (hsign (S.index j)) (hu₁ j) hW₁e)
  have hdv : HasDiscDegree (g.longFrame (S.index j) hr) Wn axis 0 := by
    have := HasDiscDegree.neg (W' := Wn) (g.isFrame_longFrame _ hr) hWv (fun _ => rfl)
      neg_axis_ne_zero (hcf.hasDiscDegree g hsign (S.index j) hr (by norm_num) hWve)
      (g.hasTurnDegree_longFrame _ hr (hsign _))
    rwa [neg_neg, neg_add_cancel] at this
  have hWne : ∀ z : ℂ, ‖z‖ ≤ 1 → Wn z = coordField (S.solidTubes T' s (S.index j))
      (fun x => -va x) (0, ((1 / 8 : ℝ) : ℂ) * z) := fun z hz => by
    rw [Link.IsSurgeryGluing.coordField_neg]
    exact congrArg Neg.neg (hWve z hz)
  have key := hd (S.index j) c Sc hScA hScb _ _ _ _ WX Wn hWXe hWne hdX hdv hbX hbv
  have hsum : (framedLinkingMatrix Tb *ᵥ fun m => -(ε (S.index m) * d (S.index m))) j =
      -∑ m, c m * d m := by
    rw [← S.index.sum_comp fun m => c m * d m, ← Finset.sum_neg_distrib]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← S.linkingMatrix_eq]
    simp only [c]
    ring
  linarith

end Published3.Links.ChargeUnique
