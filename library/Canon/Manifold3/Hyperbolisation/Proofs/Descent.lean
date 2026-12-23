/-
A hyperbolic structure of finite volume descends along a normal subgroup of finite index.
-/
import Canon.Lemmas.Hyperbolic.HausdorffVolume
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep
import Canon.Lemmas.Hyperbolic.Rigidity.QuotientVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.HolonomyIdentification.Rigidity
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Descent of hyperbolic structures to a finite normal quotient

Let `G` be a torsion free group and `H` a normal subgroup of finite index that is the group of a
complete hyperbolic structure of finite volume.  By Mostow–Prasad rigidity the conjugation of `H`
by an element of `G` is the conjugation by an isometry, and that isometry is unique, since only
the identity commutes with a group of finite covolume.  So `G` itself acts on hyperbolic space,
freely, properly discontinuously and with finite covolume.

## Main results

* `Hyperbolic.CompleteStructure.eq_one_of_forall_mul_comm`: the centraliser of a group of finite
  covolume is trivial.
* `Hyperbolic.exists_completeStructure_extension`: the descent.
-/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Hyperbolic

/-- In three dimensional Euclidean space every vector is orthogonal to some unit vector. -/
theorem exists_norm_eq_one_inner_eq_zero (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∃ η : EuclideanSpace ℝ (Fin 3), ‖η‖ = 1 ∧ ⟪η, ξ⟫ = 0 := by
  have h : (ℝ ∙ ξ)ᗮ ≠ ⊥ := fun h => by
    have h1 := (ℝ ∙ ξ).finrank_add_finrank_orthogonal
    have h2 : Module.finrank ℝ (ℝ ∙ ξ) ≤ 1 := (finrank_span_le_card _).trans (by simp)
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_⟩
  have hvξ : ⟪ξ, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
  rw [real_inner_smul_left, real_inner_comm, hvξ, mul_zero]

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- Finitely many elements of the group of a complete structure move a point by at most `r`. -/
theorem finite_dist_le (S : CompleteStructure X) (o : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ S.Γ ∧ dist o (g o) ≤ r}.Finite :=
  (S.properlyDiscontinuous o |r|).subset fun g ⟨hg, hr⟩ =>
    ⟨hg, g o, mem_image_of_mem _ (mem_closedBall_self (abs_nonneg r)),
      mem_closedBall.2 (by rw [dist_comm]; exact hr.trans (le_abs_self r))⟩

/-- The group of a complete structure is countable. -/
theorem countable_gamma (S : CompleteStructure X) : Countable S.Γ :=
  ((countable_iUnion fun k : ℕ =>
      (S.finite_dist_le (UpperHalfSpace.mk 0 1 one_pos) k).countable).mono fun g hg => by
    obtain ⟨k, hk⟩ :=
      exists_nat_ge (dist (UpperHalfSpace.mk 0 1 one_pos) (g (UpperHalfSpace.mk 0 1 one_pos)))
    exact mem_iUnion.2 ⟨k, hg, hk⟩).to_subtype

/-- Every point has a ball disjoint from its translates by the group of a complete structure. -/
theorem exists_disjoint_ball (S : CompleteStructure X) (x : UpperHalfSpace) :
    ∃ W : Set UpperHalfSpace, IsOpen W ∧ x ∈ W ∧
      ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' W) W := by
  set F : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) := {g | g ∈ S.Γ ∧ dist x (g x) ≤ 1} \ {1}
    with hFdef
  have hF : F.Finite := (S.finite_dist_le x 1).sdiff
  obtain ⟨δ, hδ, hδ1, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ g ∈ F, δ ≤ dist x (g x) := by
    rcases F.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, by simp [h]⟩
    · obtain ⟨g, hg, hmin⟩ := exists_min_image F (fun g => dist x (g x)) hF h
      exact ⟨dist x (g x), dist_pos.2 fun e => hg.2 (S.free g hg.1.1 x e.symm), hg.1.2,
        fun g' hg' => hmin g' hg'⟩
  refine ⟨ball x (δ / 2), isOpen_ball, mem_ball_self (half_pos hδ), fun g hg hg1 =>
    Set.disjoint_left.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hgp
  rw [mem_ball] at hp hgp
  have h1 : dist x (g x) < δ := by
    have := dist_triangle x (g p) (g x)
    rw [g.dist_eq, dist_comm x (g p)] at this
    linarith
  exact (hle g ⟨⟨hg, h1.le.trans hδ1⟩, hg1⟩).not_gt h1

/-- Only the identity commutes with the group of a structure of finite volume. -/
theorem eq_one_of_forall_mul_comm (S : CompleteStructure X) (hS : S.volume ≠ ⊤)
    {T : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hT : ∀ γ ∈ S.Γ, T * γ = γ * T) : T = 1 := by
  have := S.countable_gamma
  set ι := upperHalfSpaceIsometryEquiv
  have hc : ∀ p q : UpperHalfSpace, Real.cosh (dist p q) =
      HyperboloidCoord.time (HalfSpaceModel.coord (ι p)) *
          HyperboloidCoord.time (HalfSpaceModel.coord (ι q)) -
        ⟪HalfSpaceModel.coord (ι p), HalfSpaceModel.coord (ι q)⟫ := fun p q => by
    rw [← ι.dist_eq]
    exact HalfSpaceModel.cosh_dist_coord _ _
  refine IsometryEquiv.ext fun z => dist_eq_zero.1 ?_
  refine HyperboloidCoord.apply_eq_of_commute_of_finite_covolume
    (c := fun p : UpperHalfSpace => HalfSpaceModel.coord (ι p)) hc
    exists_norm_eq_one_inner_eq_zero
    (fun v => by
      obtain ⟨q, hq⟩ := HalfSpaceModel.coord_surjective v
      exact ⟨ι.symm q, by simp only [ι.apply_symm_apply]; exact hq⟩)
    S.Γ MeasureTheory.volume (fun g _ A _ => UpperHalfSpace.volume_image_of_dist_eq fun x _ y _ => g.dist_eq x y)
    S.exists_disjoint_ball S.finite_dist_le
    (isOpen_ball.measure_pos MeasureTheory.volume
      ⟨_, mem_ball_self (x := UpperHalfSpace.mk 0 1 one_pos) one_pos⟩).ne'
    (fun x => (UpperHalfSpace.volume_ball_eq x _ 1).ge) hS
    (fun B hB hd => le_iSup₂_of_le B ⟨hB, hd⟩ le_rfl) T T.isometry
    (fun g hg x => congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f x) (hT g hg)) z

end CompleteStructure

open CompleteStructure in
/-- **Descent.** If a normal subgroup `H` of finite index of a torsion free group `G` is the group
of a complete structure of finite volume, then `G` is one too: the representation of `H` extends
to an injective homomorphism of `G` onto the group of a complete structure of volume at most that
of `H`. -/
theorem exists_completeStructure_extension {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (hS : S.volume ≠ ⊤) {G : Type*} [Group G]
    (htf : ∀ g : G, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1)
    (H : Subgroup G) [H.Normal] [H.FiniteIndex] (e : H ≃* S.Γ) :
    ∃ ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace), Function.Injective ρ ∧
      (∀ h : H, ρ h = e h) ∧
      ∃ S' : CompleteStructure (MulAction.orbitRel.Quotient ρ.range UpperHalfSpace),
        S'.Γ = ρ.range ∧ S'.volume ≤ S.volume := by
  classical
  have huniq : ∀ {T T' : UpperHalfSpace ≃ᵢ UpperHalfSpace},
      (∀ γ ∈ S.Γ, T * γ * T⁻¹ = T' * γ * T'⁻¹) → T = T' := fun {T T'} h => by
    have := S.eq_one_of_forall_mul_comm hS (T := T'⁻¹ * T) fun γ hγ => by
      have hγ' := h γ hγ
      calc T'⁻¹ * T * γ = T'⁻¹ * (T * γ * T⁻¹) * T := by group
        _ = γ * (T'⁻¹ * T) := by rw [hγ']; group
    exact (inv_mul_eq_one.1 this).symm
  -- the isometry that induces the conjugation by `g`
  choose φ hφ using fun g : G => VolumeConjecture.Expansion.SmallKnots.exists_conj_of_mulEquiv
    S S hS hS (e.symm.trans ((MulAut.conjNormal g).trans e))
  have hφ' : ∀ (g : G) (h : H), φ g * (e h).1 * (φ g)⁻¹ = (e (MulAut.conjNormal g h)).1 :=
    fun g h => by
      have := hφ g (e h)
      simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at this
      exact this.symm
  have hmul : ∀ g g', φ (g * g') = φ g * φ g' := fun g g' => huniq fun γ hγ => by
    obtain ⟨h, hh⟩ := e.surjective ⟨γ, hγ⟩
    have hh' : γ = (e h).1 := by rw [hh]
    rw [hh', hφ',
      show φ g * φ g' * (e h).1 * (φ g * φ g')⁻¹ = φ g * (φ g' * (e h).1 * (φ g')⁻¹) * (φ g)⁻¹ by
        group, hφ', hφ', map_mul, MulAut.mul_apply]
  let ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    MonoidHom.mk' φ hmul
  have hρH : ∀ h : H, ρ h = e h := fun h => huniq fun γ hγ => by
    obtain ⟨k, hk⟩ := e.surjective ⟨γ, hγ⟩
    have hk' : γ = (e k).1 := by rw [hk]
    have hconj : MulAut.conjNormal (h : G) k = h * k * h⁻¹ := Subtype.ext (by simp)
    show φ (h : G) * γ * (φ (h : G))⁻¹ = _
    rw [hk', hφ', hconj, map_mul, map_mul, map_inv]
    rfl
  -- a power of every element lies in `H`
  have hpow : ∀ g : G, g ^ H.index ∈ H := fun g => H.pow_index_mem g
  have hidx : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hfix : ∀ g : G, ∀ p, ρ g p = p → g = 1 := fun g p hp => by
    refine htf g H.index hidx ?_
    have h1 : ρ (g ^ H.index) p = p := by
      rw [map_pow]
      generalize H.index = n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ]
        show (ρ g ^ n) (ρ g p) = p
        rw [hp, ih]
    have h2 := S.free _ (e ⟨_, hpow g⟩).2 p (by rw [← hρH ⟨_, hpow g⟩]; exact h1)
    have h3 : e ⟨_, hpow g⟩ = 1 := Subtype.ext h2
    exact congrArg Subtype.val (e.injective (h3.trans (map_one e).symm))
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun g hg =>
    hfix g (UpperHalfSpace.mk 0 1 one_pos) (by rw [hg]; rfl)
  have hle : S.Γ ≤ ρ.range := fun γ hγ => by
    obtain ⟨h, hh⟩ := e.surjective ⟨γ, hγ⟩
    exact ⟨h, (hρH h).trans (congrArg Subtype.val hh)⟩
  have hprop : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ ρ.range ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
    intro c r
    obtain ⟨t, ht⟩ : ∃ t : G ⧸ H → G, ∀ q, (t q : G ⧸ H) = q := ⟨Quotient.out, Quotient.out_eq⟩
    -- the finitely many translations of the ball by coset representatives
    have hfin : ∀ q : G ⧸ H, {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace | γ ∈ S.Γ ∧
        (γ '' closedBall c (|r| + dist ((ρ (t q))⁻¹ c) c) ∩
          closedBall c (|r| + dist ((ρ (t q))⁻¹ c) c)).Nonempty}.Finite := fun q =>
      S.properlyDiscontinuous c _
    refine ((Set.finite_univ (α := G ⧸ H)).biUnion fun q _ =>
      (hfin q).image (fun γ => ρ (t q) * γ)).subset ?_
    rintro _ ⟨⟨g, rfl⟩, _, ⟨p, hp, rfl⟩, hgp⟩
    set q : G ⧸ H := (g : G ⧸ H) with hq
    have hmem : (t q)⁻¹ * g ∈ H := QuotientGroup.eq.1 (ht q)
    refine mem_biUnion (mem_univ q) ⟨(e ⟨_, hmem⟩).1, ⟨(e _).2, (e ⟨_, hmem⟩).1 p,
      mem_image_of_mem _ ?_, ?_⟩, ?_⟩
    · rw [mem_closedBall] at hp ⊢
      linarith [le_abs_self r, dist_nonneg (x := (ρ (t q))⁻¹ c) (y := c)]
    · rw [mem_closedBall] at hgp ⊢
      rw [← hρH ⟨_, hmem⟩, map_mul, map_inv]
      show dist ((ρ (t q))⁻¹ (ρ g p)) c ≤ _
      have h1 := dist_triangle ((ρ (t q))⁻¹ (ρ g p)) ((ρ (t q))⁻¹ c) c
      rw [IsometryEquiv.dist_eq] at h1
      linarith [le_abs_self r]
    · show ρ (t q) * (e ⟨_, hmem⟩).1 = ρ g
      rw [← hρH ⟨_, hmem⟩, ← map_mul, mul_inv_cancel_left]
  refine ⟨ρ, hinj, hρH, ⟨ρ.range, ?_, hprop, Homeomorph.refl _⟩, rfl, ?_⟩
  · rintro _ ⟨g, rfl⟩ p hp
    rw [hfix g p hp, map_one]
  · exact iSup₂_le fun B hB => le_iSup₂_of_le B
      ⟨hB.1, fun g hg hg1 => hB.2 g (hle hg) hg1⟩ le_rfl

end Hyperbolic

end
