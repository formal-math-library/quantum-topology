import Canon.Other.Proofs.FactorizationHomology.StandardConfigurations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.PathValue

/-!
# Values of the standard motions at round discs in the half plane

The shadow of a motion of small discs inside round discs in the half plane stays there, its order
is that of the discs and inside each disc that of the centres, and its framings point as the
factors. So moving three discs along a row and growing a half change nothing, the half turn of two
discs is one positive crossing and the full turn of a disc one turn.

## Main results

* `Canon.GluingPattern.IsHalfPlaneRound.patternValue_map_motion`: the value of a motion.
* `Canon.GluingPattern.IsHalfPlaneRound.patternValue_map_assoc`,
  `Canon.GluingPattern.IsHalfPlaneRound.patternValue_map_grow`,
  `Canon.GluingPattern.IsHalfPlaneRound.patternValue_map_halfTurn`,
  `Canon.GluingPattern.IsHalfPlaneRound.patternValue_map_fullTurn`: the standard ones.
-/

open CategoryTheory MonoidalCategory Set Topology Complex
open scoped unitInterval Real

noncomputable section

namespace Canon.GluingPattern.IsHalfPlaneRound

open ListedMove

universe v u

variable {n : ℕ} {P : GluingPattern n}

section Motion

variable {r s : ℕ} {e : DiscEmbeddings P.orientation r} {a : Fin r → ℝ}
  (h : P.IsHalfPlaneRound e a)

include h

/-- The shadow of smaller discs is in the half plane. -/
theorem inHalfPlane_shadow_precomp (c : DiscConfiguration s r) :
    P.InHalfPlane (P.shadow s (c.precomp e)) := fun j => by
  rw [shadow_point, h.position_centres_precomp]
  exact h.im_add_mul_pos _
    (by linarith [c.inside j, norm_pos_iff.2 (c.scale_ne_zero j)])

/-- The shadow of a smaller disc is framed along its factor. -/
theorem exists_framing_shadow_precomp (c : DiscConfiguration s r) (j : Fin s) :
    ∃ u : ℝ, 0 < u ∧ (P.shadow s (c.precomp e)).framing j = u * c.scale j := by
  obtain ⟨u, hu, e'⟩ := (IsRound.precomp h.isRound c).exists_shadow_framing j
  exact ⟨u * a (c.target j), mul_pos hu (h.pos _), by rw [e']; push_cast; ring⟩

/-- Smaller discs in different discs compare as these. -/
theorem key_lt_of_target_ne (c c' : DiscConfiguration s r) (hc : c'.target = c.target)
    {i j : Fin s} (hij : c.target i ≠ c.target j)
    (hlt : P.key (P.shadow s (c.precomp e)) i < P.key (P.shadow s (c.precomp e)) j) :
    P.key (P.shadow s (c'.precomp e)) i < P.key (P.shadow s (c'.precomp e)) j := by
  set x := fun b => (P.position (e.centres b)).re with hx
  have near : ∀ (d : DiscConfiguration s r) k,
      |(P.position ((d.precomp e).centres k)).re - x (d.target k)| < a (d.target k) := fun d k => by
    rw [h.position_centres_precomp, hx]
    simp only [add_re, re_ofReal_mul, add_sub_cancel_left, abs_mul, abs_of_pos (h.pos _)]
    exact mul_lt_of_lt_one_right (h.pos _) ((abs_re_le_norm _).trans_lt
      (by linarith [d.inside k, norm_pos_iff.2 (d.scale_ne_zero k)]))
  have hs := h.separated _ _ hij
  have h₁ := abs_lt.1 (near c i)
  have h₂ := abs_lt.1 (near c j)
  have h₃ := abs_lt.1 (near c' i)
  have h₄ := abs_lt.1 (near c' j)
  rw [hc] at h₃ h₄
  rcases le_or_gt (x (c.target i)) (x (c.target j)) with hle | hgt
  · rw [abs_of_nonpos (by simp only [hx] at hle; linarith)] at hs
    exact lexKey_lt_lexKey.2 (.inl (by simp only [hx, shadow_point] at *; linarith))
  · rw [abs_of_pos (by simp only [hx] at hgt; linarith)] at hs
    rcases lexKey_lt_lexKey.1 hlt with hlt | ⟨hlt, -⟩ <;>
      (simp only [hx, shadow_point] at *; linarith)

/-- Smaller discs in one disc compare as their centres. -/
theorem key_lt_iff_of_target_eq (c : DiscConfiguration s r) {i j : Fin s}
    (hij : c.target i = c.target j) :
    P.key (P.shadow s (c.precomp e)) i < P.key (P.shadow s (c.precomp e)) j ↔
      lexKey (c.centre i) < lexKey (c.centre j) := by
  simp only [key, shadow_point, h.position_centres_precomp, hij, lexKey_lt_lexKey, add_re, add_im,
    re_ofReal_mul, im_ofReal_mul, add_lt_add_iff_left, add_right_inj,
    mul_lt_mul_iff_right₀ (h.pos _), mul_right_inj' (h.pos _).ne']

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {am : Mon A} {J : Fin n → (freeModule am ≅ freeModule am)} (hJ : P.JumpsExchange J)

/-- The value of a motion inside round discs in the half plane: the turns of the arguments of the
factors and the positive braid, when inside each disc a pair out of its first order stays so for a
while. -/
theorem patternValue_map_motion (m : DiscMotion s r) {x y : DiscEmbeddings P.orientation s}
    (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y) (θ : Fin s → I → ℝ)
    (hθ : ∀ j, Continuous (θ j))
    (hf : ∀ t j, ∃ u : ℝ, 0 < u ∧ (m.config t).scale j = u * exp ((θ j t : ℂ) * Complex.I))
    (hord : ∀ i j, m.target i = m.target j →
      lexKey ((m.config 0).centre i) < lexKey ((m.config 0).centre j) →
        IsOpen {t | lexKey ((m.config t).centre j) < lexKey ((m.config t).centre i)}) :
    (patternValue J hJ s).map (pathHom ((m.path e hx hy).map (P.shadow s).continuous)) =
      (turnValue am (fun j => toIocDiv Real.two_pi_pos (-π) (θ j 1) -
        toIocDiv Real.two_pi_pos (-π) (θ j 0)) (keyList (P.key (P.shadow s x))) ≪≫
          braid am (P.key (P.shadow s x)) (P.key (P.shadow s y))).hom := by
  subst hx hy
  refine patternValue_map_of_arg hJ _
    (fun t j b => P.notMem_cocore_of_inHalfPlane (h.inHalfPlane_shadow_precomp (m.config t)) j b)
    θ hθ (fun t j => ?_) fun i j hij => ?_
  · obtain ⟨u, hu, e₁⟩ := h.exists_framing_shadow_precomp (m.config t) j
    obtain ⟨w, hw, e₂⟩ := hf t j
    exact ⟨u * w, mul_pos hu hw, e₁.trans (by rw [e₂]; push_cast; ring)⟩
  · show IsOpen {t | P.key (P.shadow s ((m.config t).precomp e)) j <
      P.key (P.shadow s ((m.config t).precomp e)) i}
    by_cases ht : m.target i = m.target j
    · have ht' : ∀ t, (m.config t).target i = (m.config t).target j := fun t => by
        rw [m.target_eq, ht]
      simpa only [h.key_lt_iff_of_target_eq _ (ht' _).symm] using
        hord i j ht ((h.key_lt_iff_of_target_eq _ (ht' 0)).1 hij)
    · convert isOpen_empty (X := I)
      exact eq_empty_iff_forall_notMem.2 fun t hlt => lt_asymm hlt
        (h.key_lt_of_target_ne (m.config 0) (m.config t) (by rw [m.target_eq, m.target_eq])
          (by rw [m.target_eq]; exact ht) hij)

omit hJ in
/-- A motion which keeps the centres in each disc in order keeps the order of the shadow. -/
theorem keyList_shadow_motion (m : DiscMotion s r) {x y : DiscEmbeddings P.orientation s}
    (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y)
    (hord : ∀ t i j, m.target i = m.target j →
      lexKey ((m.config 0).centre i) < lexKey ((m.config 0).centre j) →
        lexKey ((m.config t).centre i) < lexKey ((m.config t).centre j)) :
    keyList (P.key (P.shadow s x)) = keyList (P.key (P.shadow s y)) := by
  subst hx hy
  refine (keyList_eq_keyList (P.injective_key _) (P.injective_key _) fun i j hij => ?_).symm
  by_cases ht : m.target i = m.target j
  · have ht' : ∀ t, (m.config t).target i = (m.config t).target j := fun t => by
      rw [m.target_eq, ht]
    exact (h.key_lt_iff_of_target_eq _ (ht' 1)).2
      (hord 1 i j ht ((h.key_lt_iff_of_target_eq _ (ht' 0)).1 hij))
  · exact h.key_lt_of_target_ne (m.config 0) (m.config 1) (by rw [m.target_eq, m.target_eq])
      (by rw [m.target_eq]; exact ht) hij

/-- A motion with positive factors which keeps the centres in each disc in order changes
nothing. -/
theorem patternValue_map_motion_of_order (m : DiscMotion s r)
    {x y : DiscEmbeddings P.orientation s} (hx : (m.config 0).precomp e = x)
    (hy : (m.config 1).precomp e = y)
    (hs : ∀ t j, ∃ u : ℝ, 0 < u ∧ (m.config t).scale j = u)
    (hord : ∀ t i j, m.target i = m.target j →
      lexKey ((m.config 0).centre i) < lexKey ((m.config 0).centre j) →
        lexKey ((m.config t).centre i) < lexKey ((m.config t).centre j)) :
    (patternValue J hJ s).map (pathHom ((m.path e hx hy).map (P.shadow s).continuous)) =
      eqToHom (congrArg (value am) (h.keyList_shadow_motion m hx hy hord)) := by
  rw [h.patternValue_map_motion hJ m hx hy 0 (fun _ => continuous_const)
    (fun t j => by simpa using hs t j) fun i j ht hlt => by
      convert isOpen_empty (X := I)
      exact eq_empty_iff_forall_notMem.2 fun t hlt' => lt_asymm hlt' (hord t i j ht hlt),
    show (fun j : Fin s => toIocDiv Real.two_pi_pos (-π) ((0 : Fin s → I → ℝ) j 1) -
        toIocDiv Real.two_pi_pos (-π) ((0 : Fin s → I → ℝ) j 0)) = 0 from
      funext fun j => sub_self _,
    turnValue_zero, Iso.refl_trans]
  exact (congrArg Iso.hom (braid_eq_eqToIso (a := am) (h.keyList_shadow_motion m hx hy hord))).trans
    rfl

end Motion

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {am : Mon A} {J : Fin n → (freeModule am ≅ freeModule am)} (hJ : P.JumpsExchange J)

/-- The centres of three discs in a row keep their order while they move along it. -/
theorem lexKey_centre_assoc {r : ℕ} (t : I) (i j : Fin (r + 3))
    (ht : (DiscMotion.assoc r).target i = (DiscMotion.assoc r).target j)
    (hij : lexKey (((DiscMotion.assoc r).config 0).centre i) <
      lexKey (((DiscMotion.assoc r).config 0).centre j)) :
    lexKey (((DiscMotion.assoc r).config t).centre i) <
      lexKey (((DiscMotion.assoc r).config t).centre j) := by
  have := t.2.1
  have := t.2.2
  revert i j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) <;>
    simp only [DiscMotion.assoc, Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply,
      lexKey_lt_lexKey, ofReal_re, ofReal_im, zero_re, zero_im, Icc.coe_zero] <;>
    intro ht hij <;> first
    | exact absurd ht (Fin.succ_ne_zero _)
    | exact absurd ht.symm (Fin.succ_ne_zero _)
    | (norm_num at hij; done)
    | exact Or.inl (by linarith)

/-- A disc grown out of a half stays alone in its disc. -/
theorem lexKey_centre_grow {r : ℕ} (ε : ℂ) (hε : ‖ε‖ = 1) (t : I) (i j : Fin (r + 1))
    (ht : (DiscMotion.grow r ε hε).target i = (DiscMotion.grow r ε hε).target j)
    (hij : lexKey (((DiscMotion.grow r ε hε).config 0).centre i) <
      lexKey (((DiscMotion.grow r ε hε).config 0).centre j)) :
    lexKey (((DiscMotion.grow r ε hε).config t).centre i) <
      lexKey (((DiscMotion.grow r ε hε).config t).centre j) := by
  obtain rfl : i = j := ht
  exact absurd hij (lt_irrefl _)

/-- Straightening three discs changes nothing. -/
theorem patternValue_map_assoc {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)}
    {a : Fin (r + 1) → ℝ} (h : P.IsHalfPlaneRound e a) {x y : DiscEmbeddings P.orientation (r + 3)}
    (hx : ((DiscMotion.assoc r).config 0).precomp e = x)
    (hy : ((DiscMotion.assoc r).config 1).precomp e = y) :
    (patternValue J hJ (r + 3)).map
        (pathHom (((DiscMotion.assoc r).path e hx hy).map (P.shadow (r + 3)).continuous)) =
      eqToHom (congrArg (value am) (h.keyList_shadow_motion _ hx hy lexKey_centre_assoc)) :=
  h.patternValue_map_motion_of_order hJ _ hx hy (fun t => by
    have := t.2.1
    have := t.2.2
    refine Fin.cases ⟨(1 + (t : ℝ)) / 4, by linarith, ?_⟩ (Fin.cases ⟨1 / 4, by norm_num, ?_⟩
      (Fin.cases ⟨(2 - (t : ℝ)) / 4, by linarith, ?_⟩ fun i => ⟨1, one_pos, ?_⟩)) <;>
      simp only [DiscMotion.assoc, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, ofReal_one])
    lexKey_centre_assoc

/-- Growing a half changes nothing. -/
theorem patternValue_map_grow {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)}
    {a : Fin (r + 1) → ℝ} (h : P.IsHalfPlaneRound e a) (ε : ℂ) (hε : ‖ε‖ = 1)
    {x y : DiscEmbeddings P.orientation (r + 1)}
    (hx : ((DiscMotion.grow r ε hε).config 0).precomp e = x)
    (hy : ((DiscMotion.grow r ε hε).config 1).precomp e = y) :
    (patternValue J hJ (r + 1)).map
        (pathHom (((DiscMotion.grow r ε hε).path e hx hy).map (P.shadow (r + 1)).continuous)) =
      eqToHom (congrArg (value am)
        (h.keyList_shadow_motion _ hx hy (lexKey_centre_grow ε hε))) :=
  h.patternValue_map_motion_of_order hJ _ hx hy (fun t => by
    have := t.2.1
    refine Fin.cases ⟨(1 + (t : ℝ)) / 2, by linarith, ?_⟩ fun i => ⟨1, one_pos, ?_⟩ <;>
      simp [DiscMotion.grow]) (lexKey_centre_grow ε hε)

/-- The half turn of two discs is one positive crossing. -/
theorem patternValue_map_halfTurn {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)}
    {a : Fin (r + 1) → ℝ} (h : P.IsHalfPlaneRound e a) {x y : DiscEmbeddings P.orientation (r + 2)}
    (hx : ((DiscMotion.halfTurn r).config 0).precomp e = x)
    (hy : ((DiscMotion.halfTurn r).config 1).precomp e = y) :
    (patternValue J hJ (r + 2)).map
        (pathHom (((DiscMotion.halfTurn r).path e hx hy).map (P.shadow (r + 2)).continuous)) =
      (braid am (P.key (P.shadow (r + 2) x)) (P.key (P.shadow (r + 2) y))).hom := by
  rw [h.patternValue_map_motion hJ _ hx hy 0 (fun _ => continuous_const) (fun t => by
      refine Fin.cases ⟨1 / 2, by norm_num, ?_⟩ (Fin.cases ⟨1 / 2, by norm_num, ?_⟩
        fun i => ⟨1, one_pos, ?_⟩) <;> simp [DiscMotion.halfTurn]) ?_,
    show (fun j : Fin (r + 2) => toIocDiv Real.two_pi_pos (-π) ((0 : Fin (r + 2) → I → ℝ) j 1) -
        toIocDiv Real.two_pi_pos (-π) ((0 : Fin (r + 2) → I → ℝ) j 0)) = 0 from
      funext fun j => sub_self _,
    turnValue_zero, Iso.refl_trans]
  refine Fin.cases (Fin.cases ?_ (Fin.cases ?_ fun j => ?_))
    (Fin.cases (Fin.cases ?_ (Fin.cases ?_ fun j => ?_))
      fun i => Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) <;>
    intro ht hij
  all_goals first
    | (simp [DiscMotion.halfTurn, (Fin.succ_ne_zero _).symm] at ht; done)
    | (norm_num [DiscMotion.halfTurn, lexKey_lt_lexKey] at hij; done)
    | skip
  · convert isOpen_lt (f := fun t : I => Real.cos (π * (t : ℝ))) (g := fun _ => (0 : ℝ))
      (by fun_prop) continuous_const using 1
    ext t
    have hs : 0 ≤ Real.sin (π * (t : ℝ)) := Real.sin_nonneg_of_mem_Icc
      ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩
    simp [DiscMotion.halfTurn, lexKey_lt_lexKey, exp_re, exp_im]
    refine ⟨fun h' => ?_, fun h' => .inl (by linarith)⟩
    rcases h' with h' | ⟨-, h'⟩ <;> linarith

/-- The full turn of a disc is one turn. -/
theorem patternValue_map_fullTurn {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)}
    {a : Fin (r + 1) → ℝ} (h : P.IsHalfPlaneRound e a) :
    (patternValue J hJ (r + 1)).map
        (pathHom (((DiscMotion.fullTurn r).path e (DiscMotion.fullTurn_zero e)
          (DiscMotion.fullTurn_one e)).map (P.shadow (r + 1)).continuous)) =
      (turnValue am (Pi.single 0 1) (keyList (P.key (P.shadow (r + 1) e)))).hom := by
  rw [h.patternValue_map_motion hJ _ (DiscMotion.fullTurn_zero e) (DiscMotion.fullTurn_one e)
    (fun j t => (Fin.cons (2 * π * (t : ℝ)) 0 : Fin (r + 1) → ℝ) j)
    (Fin.cases (by simp; fun_prop) fun i => by simpa using continuous_const)
    (fun t => Fin.cases ⟨1, one_pos, by simp [DiscMotion.fullTurn]⟩
      fun i => ⟨1, one_pos, by simp [DiscMotion.fullTurn]⟩)
    (fun i j ht hij => by
      obtain rfl : i = j := ht
      exact absurd hij (lt_irrefl _)),
    braid_self, Iso.trans_refl]
  have d2 : toIocDiv Real.two_pi_pos (-π) (2 * π) = 1 :=
    toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  have d0 : toIocDiv Real.two_pi_pos (-π) (0 : ℝ) = 0 :=
    toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  refine congrArg (fun m => (turnValue am m _).hom) (funext fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [d0, d2]

end Canon.GluingPattern.IsHalfPlaneRound

end
