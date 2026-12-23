/-
A compact manifold whose interior is hyperbolic is atoroidal.
-/
import Canon.Lemmas.EulerStructure.TorusEmbedding
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.Endgame.Cusps
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Manifold3.Atoroidal

/-!
# Singular tori in hyperbolic manifolds

The group of a torus that is injective on fundamental groups goes to two independent commuting
translations of one horospherical coordinate.  Straight segments in that coordinate move the torus
to a horospherical torus of any height, and a high one avoids a given compact set.  In the interior
of a compact manifold the tori that avoid the complement of a collar go into the boundary.

## Main results

* `Hyperbolic.CompleteStructure.exists_homotopic_torus_notMem`: an injective torus leaves every
  compact set.
* `Manifold3.isAtoroidal_of_completeStructure`: a compact manifold with hyperbolic interior is
  atoroidal.
-/

noncomputable section

open Set Topology
open scoped unitInterval MatrixGroups
open SmoothEulerStructure (torusExp torusExp_eq_iff)

namespace Hyperbolic

/-- The covering of the torus by the plane, with a parameter, is a quotient map. -/
theorem isQuotientMap_id_prodMap_torusExp (A : Type*) [TopologicalSpace A] :
    IsQuotientMap (Prod.map (id : A → A) torusExp) :=
  (IsOpenQuotientMap.id.prodMap (Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap
    Circle.isOpenQuotientMap_exp_two_pi_mul)).isQuotientMap

/-- A loop of the circle that winds a number of times other than zero is essential. -/
theorem eq_zero_of_homotopic_refl {x : Circle} {p : Path x x} (hp : p.Homotopic (Path.refl x))
    {m : ℤ} (h : ∀ t : I, p t = Circle.exp (2 * Real.pi * ((t : ℝ) * m))) : m = 0 := by
  have hx : x = Circle.exp 0 := by simpa using h 0
  let Γ₀ : C(I, ℝ) := ⟨fun t => 2 * Real.pi * ((t : ℝ) * m), by fun_prop⟩
  let Γ₁ : C(I, ℝ) := ContinuousMap.const I 0
  have hrel : ((⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp Γ₀).HomotopicRel
      ((⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp Γ₁) {0, 1} := by
    have e₀ : (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp Γ₀ =
        p.toContinuousMap := ContinuousMap.ext fun t => (h t).symm
    have e₁ : (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle)).comp Γ₁ =
        (Path.refl x).toContinuousMap := ContinuousMap.ext fun _ => hx.symm
    rw [e₀, e₁]
    exact hp
  obtain ⟨F⟩ := (Circle.isCoveringMap_exp.homotopicRel_iff_comp
    (S := ({0, 1} : Set I)) (f₀ := Γ₀) (f₁ := Γ₁) ⟨0, Or.inl rfl, by simp [Γ₀, Γ₁]⟩).2 hrel
  have h1 : Γ₀ 1 = Γ₁ 1 := (F.eq_fst 0 (Or.inr rfl)).symm.trans (F.eq_snd 0 (Or.inr rfl))
  simpa [Γ₀, Γ₁, Real.pi_ne_zero] using h1

open UpperHalfSpace

namespace CompleteStructure

variable {Y : Type*} [TopologicalSpace Y] (S : CompleteStructure Y)

/-- **The two elements of an injective torus.**  A lift to hyperbolic space of a map of the torus
that is injective on fundamental groups moves by two independent commuting elements. -/
theorem exists_lift_torus (f : C(Circle × Circle, Y))
    (hf : ∀ p, Function.Injective (FundamentalGroup.map f p)) :
    ∃ (F : C(ℝ × ℝ, UpperHalfSpace)) (a b : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      a ∈ S.Γ ∧ b ∈ S.Γ ∧ a * b = b * a ∧ (∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) ∧
      (∀ v, S.proj (F v) = f (torusExp v)) ∧
      (∀ v, F (v + (1, 0)) = a (F v)) ∧ ∀ v, F (v + (0, 1)) = b (F v) := by
  have cov := S.proj_isCoveringMap
  have hexp : Continuous torusExp := by unfold torusExp; fun_prop
  obtain ⟨q₀, hq₀⟩ := S.proj_surj (f (torusExp 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts (f.comp ⟨torusExp, hexp⟩) 0 q₀ hq₀
  have hF' : ∀ v, S.proj (F v) = f (torusExp v) := congrFun hF
  have hper : ∀ (v : ℝ × ℝ) (k : ℤ × ℤ), torusExp (v + ((k.1 : ℝ), (k.2 : ℝ))) = torusExp v :=
    fun v k => ((torusExp_eq_iff _ _).2 ⟨k, rfl⟩).symm
  have key : ∀ e : ℝ × ℝ, (∀ v, torusExp (v + e) = torusExp v) →
      ∃ γ ∈ S.Γ, ∀ v, F (v + e) = γ (F v) := by
    intro e he
    obtain ⟨γ, hγ, hγe⟩ := S.proj_eq_iff_exists_mem.1
      (show S.proj (F 0) = S.proj (F (0 + e)) by rw [hF', hF', he])
    refine ⟨γ, hγ, fun v => congrFun (cov.eq_of_comp_eq (g₁ := fun v => F (v + e))
      (g₂ := fun v => γ (F v)) (by fun_prop) (γ.continuous.comp F.continuous) ?_ 0 hγe.symm) v⟩
    funext v
    show S.proj (F (v + e)) = S.proj (γ (F v))
    rw [hF', he, ← hF', S.proj_eq_iff_exists_mem]
    exact ⟨γ, hγ, rfl⟩
  obtain ⟨a, ha, hFa⟩ := key (1, 0) fun v => by simpa using hper v (1, 0)
  obtain ⟨b, hb, hFb⟩ := key (0, 1) fun v => by simpa using hper v (0, 1)
  have hab : a * b = b * a := by
    have h : a (b (F 0)) = b (a (F 0)) := by
      rw [← hFb, ← hFa, ← hFa, ← hFb, add_right_comm]
    refine mul_inv_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.mul_mem ha hb)
      (S.Γ.inv_mem (S.Γ.mul_mem hb ha))) (b (a (F 0))) ?_)
    show (a * b) ((b * a)⁻¹ ((b * a) (F 0))) = _
    rw [IsometryEquiv.inv_apply_self]
    exact h
  refine ⟨F, a, b, ha, hb, hab, fun m n hmn => ?_, hF', hFa, hFb⟩
  have hpow : ∀ (c : UpperHalfSpace ≃ᵢ UpperHalfSpace) (e : ℝ × ℝ),
      (∀ v, F (v + e) = c (F v)) → ∀ (k : ℤ) (v : ℝ × ℝ),
        F (v + (k : ℝ) • e) = (c ^ k) (F v) := by
    intro c e hc k
    induction k using Int.induction_on with
    | zero => intro v; simp
    | succ i hi =>
      intro v
      rw [zpow_add_one, IsometryEquiv.mul_apply, ← hc v, ← hi]
      congr 1
      push_cast
      module
    | pred i hi =>
      intro v
      rw [zpow_sub_one, IsometryEquiv.mul_apply,
        show c⁻¹ (F v) = F (v - e) from c.injective
          (by rw [IsometryEquiv.apply_inv_self, ← hc, sub_add_cancel]),
        ← hi]
      congr 1
      push_cast
      module
  have hmn' : F (((m : ℝ), (n : ℝ))) = F 0 := by
    have h := hpow b (0, 1) hFb n ((m : ℝ) • (1, 0))
    rw [← zero_add ((m : ℝ) • ((1, 0) : ℝ × ℝ)), hpow a (1, 0) hFa m 0, ← IsometryEquiv.mul_apply,
      ((Commute.zpow_zpow (show Commute a b from hab) m n).eq.symm.trans hmn)] at h
    simpa using h
  -- the straight loop of the torus is sent to a loop with a closed lift
  let ℓ : Path (0 : ℝ × ℝ) ((m : ℝ), (n : ℝ)) :=
    { toFun := fun t => (t : ℝ) • ((m : ℝ), (n : ℝ))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hend : torusExp ((m : ℝ), (n : ℝ)) = torusExp 0 := by simpa using hper 0 (m, n)
  let δ : Path (torusExp 0) (torusExp 0) := (ℓ.map hexp).cast rfl hend.symm
  let Λ : Path (F 0) (F 0) := (ℓ.map F.continuous).cast rfl hmn'.symm
  have hnull : δ.Homotopic (Path.refl _) := by
    by_contra hδ
    refine FundamentalGroup.not_injective_map_of_path f δ hδ ?_ (hf _)
    have h := ((SimplyConnectedSpace.paths_homotopic Λ (Path.refl _)).map
      ⟨S.proj, S.proj_continuous⟩)
    have e₁ : (Λ.map S.proj_continuous).cast (hF' 0).symm (hF' 0).symm =
        δ.map f.continuous := Path.ext (funext fun t => hF' _)
    have e₂ : ((Path.refl (F 0)).map S.proj_continuous).cast (hF' 0).symm (hF' 0).symm =
        Path.refl (f (torusExp 0)) := Path.ext (funext fun _ => hF' 0)
    rw [← e₁, ← e₂]
    exact h.pathCast _ _
  constructor
  · exact eq_zero_of_homotopic_refl (p := δ.map continuous_fst)
      (hnull.map ⟨Prod.fst, continuous_fst⟩) fun t => rfl
  · exact eq_zero_of_homotopic_refl (p := δ.map continuous_snd)
      (hnull.map ⟨Prod.snd, continuous_snd⟩) fun t => rfl

/-- **An injective torus leaves every compact set.** -/
theorem exists_homotopic_torus_notMem (hS : S.Γ ≤ orientationPreserving)
    (f : C(Circle × Circle, Y)) (hf : ∀ p, Function.Injective (FundamentalGroup.map f p))
    {K : Set Y} (hK : IsCompact K) :
    ∃ g : C(Circle × Circle, Y), f.Homotopic g ∧ ∀ p, g p ∉ K := by
  obtain ⟨F, a, b, ha, hb, hab, hind, hF, hFa, hFb⟩ := S.exists_lift_torus f hf
  obtain ⟨P, u, v, hli, hPa, hPb⟩ :=
    exists_cuspCoordinate S.properlyDiscontinuous S.free ha hb hS hab hind
  have hshift : ∀ w p, UpperHalfSpace.shift w p = translation w p :=
    fun w p => UpperHalfSpace.ext rfl rfl
  have hu : u ≠ 0 := hli.ne_zero 0
  obtain ⟨K', hK', hKK'⟩ := S.exists_isCompact_subset_proj_image hK
  obtain ⟨T, hT, hTK⟩ := S.exists_forall_lt_t_apply_notMem (g := P) (m := ⟨a, ha⟩) hu
    (fun p => by rw [hshift]; show a (P • p) = _; rw [hPa, conj_translation_smul]) hK'
  -- straight segments in the coordinate of the cusp
  let Q : ℝ × ℝ → UpperHalfSpace := fun x => P⁻¹ • F x
  have hQc : Continuous Q := (continuous_const_smul _).comp F.continuous
  let z : I × (ℝ × ℝ) → ℂ := fun q =>
    (1 - ((q.1 : ℝ) : ℂ)) * (Q q.2).z + ((q.1 : ℝ) : ℂ) * ((q.2.1 : ℂ) * u + (q.2.2 : ℂ) * v)
  let t : I × (ℝ × ℝ) → ℝ := fun q => (1 - (q.1 : ℝ)) * (Q q.2).t + (q.1 : ℝ) * (T + 1)
  have ht : ∀ q, 0 < t q := fun q => by
    have h1 := (Q q.2).t_pos
    rcases eq_or_lt_of_le q.1.2.2 with h | h
    · simp only [t, h]; linarith
    · have := q.1.2.1
      simp only [t]
      nlinarith
  let R : C(I × (ℝ × ℝ), Y) := ⟨fun q => S.proj (P • UpperHalfSpace.mk (z q) (t q) (ht q)), by
    refine S.proj_continuous.comp ((continuous_const_smul P).comp ?_)
    have hz : Continuous fun x => (Q x).z :=
      (continuous_fst.comp UpperHalfSpace.continuous_coords).comp hQc
    have ht' : Continuous fun x => (Q x).t :=
      (continuous_snd.comp UpperHalfSpace.continuous_coords).comp hQc
    have hz₁ : Continuous fun q : I × (ℝ × ℝ) => (Q q.2).z := hz.comp continuous_snd
    have ht₁ : Continuous fun q : I × (ℝ × ℝ) => (Q q.2).t := ht'.comp continuous_snd
    exact Continuous.subtype_mk (by dsimp only [z, t]; fun_prop) _⟩
  -- both generators move the segments as translations do
  have hstep : ∀ (c : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : ℂ) (e : ℝ × ℝ), c ∈ S.Γ →
      c = moebius P * translation w * (moebius P)⁻¹ → (∀ x, F (x + e) = c (F x)) →
      ((e.1 : ℂ) * u + (e.2 : ℂ) * v = w) → ∀ s x, R (s, x + e) = R (s, x) := by
    intro c w e hc hcw hFe he s x
    have hQe : Q (x + e) = translation w (Q x) := by
      show P⁻¹ • F (x + e) = _
      rw [hFe, hcw, inv_smul_eq_iff]
      conv_lhs => rw [← smul_inv_smul P (F x), conj_translation_smul]
    refine S.proj_eq_iff_exists_mem.2 ⟨c⁻¹, S.Γ.inv_mem hc, ?_⟩
    refine c.injective ?_
    rw [IsometryEquiv.apply_inv_self, hcw, conj_translation_smul]
    refine congrArg (P • ·) (UpperHalfSpace.ext ?_ ?_)
    · show z (s, x + e) = z (s, x) + w
      simp only [z, hQe, translation_apply_z, Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
      rw [← he]
      ring
    · show t (s, x + e) = t (s, x)
      simp only [t, hQe, translation_apply_t]
  have h₁ := hstep a u (1, 0) ha hPa hFa (by simp)
  have h₂ := hstep b v (0, 1) hb hPb hFb (by simp)
  have hfac : Function.FactorsThrough R (Prod.map id torusExp) := by
    rintro ⟨s, x⟩ ⟨s', x'⟩ h
    obtain ⟨rfl, hx⟩ := Prod.mk_inj.1 h
    obtain ⟨k, rfl⟩ := (torusExp_eq_iff x x').1 hx
    exact (FundamentalGroup.plane_apply_add_int (F := fun y => R (s, y))
      (fun p q => by simpa using h₁ s (p, q)) (fun p q => by simpa using h₂ s (p, q))
      x k.1 k.2).symm
  let q : C(I × (ℝ × ℝ), I × (Circle × Circle)) :=
    ⟨Prod.map id torusExp, (isQuotientMap_id_prodMap_torusExp I).continuous⟩
  have hq : IsQuotientMap q := isQuotientMap_id_prodMap_torusExp I
  let H := hq.lift R hfac
  have hH : ∀ s x, H (s, torusExp x) = R (s, x) := fun s x =>
    congrArg (fun φ : C(I × (ℝ × ℝ), Y) => φ (s, x)) (hq.lift_comp R hfac)
  let g : C(Circle × Circle, Y) := H.comp ⟨fun p => (1, p), by fun_prop⟩
  refine ⟨g, ⟨⟨H, fun p => ?_, fun _ => rfl⟩⟩, fun p hp => ?_⟩
  · obtain ⟨x, rfl⟩ := SmoothEulerStructure.torusExp_surjective p
    refine (hH 0 x).trans ((congrArg S.proj ?_).trans (hF x))
    rw [← smul_inv_smul P (F x)]
    exact congrArg (P • ·) (UpperHalfSpace.ext (by simp [z, Q]) (by simp [t, Q]))
  · obtain ⟨x, rfl⟩ := SmoothEulerStructure.torusExp_surjective p
    obtain ⟨y, hy, hyp⟩ := hKK' ((hH 1 x) ▸ hp)
    obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_mem.1 hyp.symm
    refine hTK (UpperHalfSpace.mk (z (1, x)) (t (1, x)) (ht _)) ?_ γ hγ (hγy ▸ hy)
    show T < t (1, x)
    simp [t]

end CompleteStructure

end Hyperbolic

namespace Manifold3

/-- **A compact manifold with hyperbolic interior is atoroidal.** -/
theorem isAtoroidal_of_completeStructure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ)
    (hS : S.Γ ≤ Hyperbolic.orientationPreserving) : IsAtoroidal X := by
  intro f hf
  obtain ⟨G₀, hG₀, hG₀out, -⟩ := TopManifold.exists_push_off_boundary hX
  -- push the torus off the boundary
  let f₁ : C(Circle × Circle, ↥(TopManifold.boundary 3 X)ᶜ) :=
    ⟨fun p => ⟨G₀ (f p, 1), hG₀out _⟩, by fun_prop⟩
  let incl : C(↥(TopManifold.boundary 3 X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let P₁ : f.Homotopy (incl.comp f₁) :=
    { toFun := fun q => G₀ (f q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => hG₀ _
      map_one_left := fun _ => rfl }
  have hf₁ : ∀ p, Function.Injective (FundamentalGroup.map f₁ p) := fun p α β h => by
    refine hf p ((FundamentalGroup.fundamentalGroupMulEquivOfPath (P₁.evalAt p)).injective ?_)
    rw [← FundamentalGroup.map_eq_mulEquivOfPath_evalAt P₁,
      ← FundamentalGroup.map_eq_mulEquivOfPath_evalAt P₁, FundamentalGroup.map_comp_apply,
      FundamentalGroup.map_comp_apply, h]
  -- a collar, and the compact set outside its lower half
  obtain ⟨k, hk, hk0, -, hop⟩ := TopManifold.exists_boundaryCollar hX
  set U : Set X := k '' {p | (p.2 : ℝ) < 1 / 2}
  have hU : IsOpen U := TopManifold.isOpen_image_collar_lt hk hop (by norm_num)
  have hbU : TopManifold.boundary 3 X ⊆ U := fun x hx => ⟨(⟨x, hx⟩, 0), by norm_num, hk0 _⟩
  have hK : IsCompact (Subtype.val ⁻¹' Uᶜ : Set ↥(TopManifold.boundary 3 X)ᶜ) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (compl_subset_compl.2 hbU)]
    exact hU.isClosed_compl.isCompact
  obtain ⟨g, ⟨P₂⟩, hg⟩ := S.exists_homotopic_torus_notMem hS f₁ hf₁ hK
  -- the lower half of the collar goes down to the boundary
  obtain ⟨G, hGk, -⟩ := TopManifold.exists_collarPush_map hk hop
    ⟨fun p => projIcc (0 : ℝ) 1 zero_le_one
      (((p.1 : ℝ) - (p.2 : ℝ) / 2) / (1 - (p.2 : ℝ) / 2)),
      continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => by
        linarith [p.2.2.2])⟩
    (fun s => by
      show projIcc (0 : ℝ) 1 zero_le_one (((1 : ℝ) - (s : ℝ) / 2) / (1 - (s : ℝ) / 2)) = 1
      rw [div_self (by linarith [s.2.2]), projIcc_right]
      rfl)
  let g₁ : C(Circle × Circle, X) := ⟨fun p => G (g p, 1), by fun_prop⟩
  have hg₁ : ∀ p, g₁ p ∈ TopManifold.boundary 3 X := fun p => by
    obtain ⟨⟨y, r⟩, hr, hkr⟩ : (g p : X) ∈ U := not_not.1 (hg p)
    show G ((g p : X), 1) ∈ _
    rw [← hkr, hGk]
    show k (y, projIcc (0 : ℝ) 1 zero_le_one (((r : ℝ) - (1 : ℝ) / 2) / (1 - (1 : ℝ) / 2))) ∈ _
    rw [projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hr))
      (by norm_num))]
    exact (hk0 y).symm ▸ y.2
  let P₃ : (incl.comp g).Homotopy g₁ :=
    { toFun := fun q => G (g q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => by
        obtain ⟨⟨y, r⟩, -, hkr⟩ : (g p : X) ∈ U := not_not.1 (hg p)
        show G ((g p : X), 0) = (g p : X)
        rw [← hkr, hGk]
        refine congrArg (fun r => k (y, r)) ?_
        show projIcc (0 : ℝ) 1 zero_le_one (((r : ℝ) - (0 : ℝ) / 2) / (1 - (0 : ℝ) / 2)) = r
        simp [projIcc_val]
      map_one_left := fun _ => rfl }
  exact ⟨g₁, ⟨(P₁.trans (((ContinuousMap.Homotopy.refl incl).comp P₂).trans P₃))⟩, hg₁⟩

end Manifold3

end
