import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscLift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValue

/-!
# Values of paths without jumps

Along a path of families off the cocores on which no pair of points returns to its first order the
value is the positive braid from the first order to the last, after the turns read off continuous
arguments of the framings.

## Main results

* `Canon.turnCount_polar`: the turns between vectors with close arguments.
* `Canon.GluingPattern.patternValue_map_of_arg`: the value of such a path.
* `Canon.GluingPattern.patternValue_map_of_slitPlane`: without turns it is the braid.
-/

open CategoryTheory MonoidalCategory Set Topology Filter Complex
open scoped unitInterval Real

noncomputable section

namespace Canon

/-- The turns between vectors whose arguments differ by less than a half turn. -/
theorem turnCount_polar {a b θ θ' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |θ' - θ| < π) :
    turnCount ((a : ℂ) * exp ((θ : ℂ) * Complex.I)) ((b : ℂ) * exp ((θ' : ℂ) * Complex.I)) =
      toIocDiv Real.two_pi_pos (-π) θ' - toIocDiv Real.two_pi_pos (-π) θ := by
  have e : (b : ℂ) * exp ((θ' : ℂ) * Complex.I) / ((a : ℂ) * exp ((θ : ℂ) * Complex.I)) =
      ((b / a : ℝ) : ℂ) * exp (((θ' - θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_div_mul_comm, ← exp_sub]
    push_cast
    ring_nf
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hs : arg (exp (((θ' - θ : ℝ) : ℂ) * Complex.I)) = θ' - θ := by
    rw [arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨h₁, by linarith⟩
  have hm := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) θ
  rw [turnCount, e, arg_real_mul _ (div_pos hb ha), hs, arg_real_mul _ ha, arg_exp_mul_I,
    ← toIocDiv_sub_zsmul Real.two_pi_pos]
  congr 1
  linarith

namespace GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- Along a path off the cocores on which each pair out of its first order stays so for a while,
the value is the turns read off continuous arguments of the framings and the positive braid. -/
theorem patternValue_map_of_arg {c c' : P.PointFamily r} (p : Path c c')
    (hp : ∀ t i a, (p t).point i ∉ P.cocore a) (θ : Fin r → I → ℝ) (hθ : ∀ i, Continuous (θ i))
    (hf : ∀ t i, ∃ u : ℝ, 0 < u ∧ (p t).framing i = u * exp ((θ i t : ℂ) * Complex.I))
    (hord : ∀ i j, P.key c i < P.key c j → IsOpen {t | P.key (p t) j < P.key (p t) i}) :
    (patternValue J hJ r).map (pathHom p) =
      (turnValue a (fun i => toIocDiv Real.two_pi_pos (-π) (θ i 1) -
        toIocDiv Real.two_pi_pos (-π) (θ i 0)) (keyList (P.key c)) ≪≫
          braid a (P.key c) (P.key c')).hom := by
  let k : I → Fin r → ℤ := fun t i => toIocDiv Real.two_pi_pos (-π) (θ i t)
  let U : I → Set I := fun s => {s' | p s' ∈ interior (P.moveNhd (p s)) ∧
    (∀ i, dist (P.position ((p s').point i)) (P.position ((p s).point i)) < 1 / 2) ∧
    (∀ i, |θ i s' - θ i s| < π) ∧
    ∀ i j, P.key c i < P.key c j → P.key (p s) j < P.key (p s) i →
      P.key (p s') j < P.key (p s') i}
  have hU : ∀ s, U s ∈ 𝓝 s := fun s => by
    change ∀ᶠ s' in 𝓝 s, s' ∈ U s
    simp only [U, mem_ofPred_eq, eventually_and]
    refine ⟨p.continuous.continuousAt.eventually_mem
        (interior_mem_nhds.2 (P.moveNhd_mem_nhds _)),
      eventually_all.2 fun i => ?_, eventually_all.2 fun i => ?_,
      eventually_all.2 fun i => eventually_all.2 fun j => ?_⟩
    · exact (ContinuousAt.comp (g := P.position) (f := fun x => (p x).point i)
        (P.continuousAt_position (hp s i))
        ((PointFamily.continuous_point i).comp p.continuous).continuousAt).eventually_mem
          (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    · exact ((hθ i).continuousAt (x := s)).eventually_mem (Metric.ball_mem_nhds _ Real.pi_pos)
    · by_cases h₁ : P.key c i < P.key c j
      · by_cases h₂ : P.key (p s) j < P.key (p s) i
        · exact ((hord i j h₁).eventually_mem h₂).mono fun x hx _ _ => hx
        · exact .of_forall fun x _ h => absurd h h₂
      · exact .of_forall fun x h => absurd h h₁
  let V : ∀ t : I, keyValue a (P.key c) ≅ keyValue a (P.key (p t)) := fun t =>
    turnValue a (k t - k 0) (keyList (P.key c)) ≪≫ braid a (P.key c) (P.key (p t))
  have step : ∀ s s', s' ∈ U s → V s ≪≫ moveValue J (p s) (p s') = V s' := by
    rintro s s' ⟨hm, hd, hθ', ho⟩
    have hm' := interior_subset hm
    have hn : ∀ i, P.jumps (p s) (p s') i = none := fun i => by
      refine jumps_eq hm' (o := none) trivial ?_
      have := (P.isRadius_radius (p s)).le_quarter
      simp only [landing]
      linarith [hd i]
    have ht : turns (p s) (p s') = k s' - k s := funext fun i => by
      obtain ⟨u, hu, e⟩ := hf s i
      obtain ⟨u', hu', e'⟩ := hf s' i
      rw [turns, e, e', turnCount_polar hu hu' (hθ' i)]
      rfl
    have hb : braid a (P.key c) (P.key (p s)) ≪≫ braid a (P.key (p s)) (P.key (p s')) =
        braid a (P.key c) (P.key (p s')) :=
      braid_trans (P.injective_key _) (P.injective_key _) (P.injective_key _) ho
    simp only [V]
    rw [moveValue_of_jumps_eq_none J hn, ht, Iso.trans_assoc,
      ← Iso.trans_assoc (braid a (P.key c) (P.key (p s))), ← turnValue_comm, Iso.trans_assoc, hb,
      ← Iso.trans_assoc, ← turnValue_add, show k s - k 0 + (k s' - k s) = k s' - k 0 by abel]
  let F := FundamentalGroupoid.map p.toContinuousMap ⋙ patternValue J hJ r
  let N : F ⟶ (Functor.const _).obj (keyValue a (P.key c)) :=
    natTransOfShortPaths U hU (fun s => (V s).inv) fun s s' γ hγ => by
      have hr : range (γ.map p.continuous) ⊆ interior (P.moveNhd (p s)) := by
        rintro _ ⟨x, rfl⟩
        exact (hγ ⟨x, rfl⟩).1
      refine (congrArg (· ≫ (V s').inv) (patternValue_map_short J hJ _ hr)).trans
        (Eq.trans ?_ (Category.comp_id _).symm)
      rw [← step s s' (hγ ⟨1, γ.target⟩)]
      simp only [Iso.trans_inv]
      exact Iso.hom_inv_id_assoc _ _
  let idPath : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have hN : (patternValue J hJ r).map (pathHom (idPath.map p.continuous)) ≫ (V 1).inv =
      (V 0).inv :=
    (N.naturality (X := ⟨0⟩) (Y := ⟨1⟩) (Path.Homotopic.Quotient.mk idPath)).trans
      (Category.comp_id _)
  have hV : V 0 = braid a (P.key c) (P.key (p 0)) := by
    simp only [V, sub_self, turnValue_zero]
    exact Iso.refl_trans _
  have cast : ∀ {x y : P.PointFamily r} (q : Path x y) (q' : Path c c'),
      x = c → y = c' → (∀ t, q t = q' t) →
        (patternValue J hJ r).map (pathHom q) ≫
            (turnValue a (k 1 - k 0) (keyList (P.key c)) ≪≫ braid a (P.key c) (P.key y)).inv =
          (braid a (P.key c) (P.key x)).inv →
        (patternValue J hJ r).map (pathHom q') =
          (turnValue a (k 1 - k 0) (keyList (P.key c)) ≪≫ braid a (P.key c) (P.key c')).hom := by
    rintro x y q q' rfl rfl e h
    obtain rfl : q = q' := Path.ext (funext e)
    rw [braid_self] at h
    exact ((Iso.comp_inv_eq _).1 h).trans (Category.id_comp _)
  exact cast (idPath.map p.continuous) p p.source p.target (fun _ => rfl) (hN.trans (by rw [hV]))

/-- Such a path with framings in the slit plane has as value the positive braid. -/
theorem patternValue_map_of_slitPlane {c c' : P.PointFamily r} (p : Path c c')
    (hp : ∀ t i a, (p t).point i ∉ P.cocore a) (hs : ∀ t i, (p t).framing i ∈ slitPlane)
    (hord : ∀ i j, P.key c i < P.key c j → IsOpen {t | P.key (p t) j < P.key (p t) i}) :
    (patternValue J hJ r).map (pathHom p) = (braid a (P.key c) (P.key c')).hom := by
  have hz : ∀ z : ℂ, toIocDiv Real.two_pi_pos (-π) (arg z) = 0 := fun z =>
    toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simpa using neg_pi_lt_arg z,
      by simpa [two_mul] using arg_le_pi z⟩
  rw [patternValue_map_of_arg hJ p hp (fun i t => arg ((p t).framing i))
    (fun i => continuous_iff_continuousAt.2 fun t => (continuousAt_arg (hs t i)).comp
      (f := fun t => (p t).framing i)
      ((PointFamily.continuous_framing i).comp p.continuous).continuousAt)
    (fun t i => ⟨‖(p t).framing i‖, norm_pos_iff.2 ((p t).2.2 i),
      (norm_mul_exp_arg_mul_I _).symm⟩) hord]
  simp only [hz, sub_self]
  rw [show turnValue a (fun _ : Fin r => (0 : ℤ)) (keyList (P.key c)) = Iso.refl _ from
    turnValue_zero _, Iso.refl_trans]

/-- Such a path which keeps the order changes nothing. -/
theorem patternValue_map_of_order_eq {c c' : P.PointFamily r} (p : Path c c')
    (hp : ∀ t i a, (p t).point i ∉ P.cocore a) (hs : ∀ t i, (p t).framing i ∈ slitPlane)
    (hord : ∀ t i j, P.key c i < P.key c j → P.key (p t) i < P.key (p t) j) :
    (patternValue J hJ r).map (pathHom p) = eqToHom (congrArg (value a)
      (keyList_eq_keyList (P.injective_key c) (P.injective_key c') fun i j h => by
        simpa using hord 1 i j h).symm) := by
  rw [patternValue_map_of_slitPlane hJ p hp hs fun i j h => by
    convert isOpen_empty (X := I)
    exact eq_empty_iff_forall_notMem.2 fun t ht => lt_asymm ht (hord t i j h)]
  exact (congrArg Iso.hom (braid_eq_eqToIso (a := a) (keyList_eq_keyList (P.injective_key c)
    (P.injective_key c') fun i j h => by simpa using hord 1 i j h).symm)).trans rfl

end GluingPattern

end Canon

end
