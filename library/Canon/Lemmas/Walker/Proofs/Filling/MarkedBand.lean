/-
Bands of the punctured surface of a marking that twist one handle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.DehnTwistBand
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.StableMappingClass.BoundaryTwist.OneCircle
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.Walker.Filling.HandleMarking
import Canon.Lemmas.Walker.Proofs.Filling.Band

/-!
# Bands on the handles of a punctured Heegaard surface

The punctured surface of a Heegaard splitting is homeomorphic to a surface with one boundary circle.
So for every handle of a marking and every primitive class on it there is a band in the punctured
surface whose twist acts on the slopes of the handlebodies by the transvection along this class.

## Main definitions

* `ComparisonTheorems.Walker.MovesSlopes c f φ`: the map `f` changes the slopes by `φ`.
* `ComparisonTheorems.Walker.transvect j d n`: `n` transvections of the handle `j` along `d`.

## Main results

* `ComparisonTheorems.Walker.exists_band_puncturedSurface`: the band.
* `ComparisonTheorems.Walker.movesSlopes_bandTwist`: all powers of its twist.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold ContDiff
open StableMappingClass
open Casson Casson.IsCassonOrientation
open Casson.IsWalkerInvariant (bracket)

open FiniteTypeFoundations.Regluing (bandTwist bandTwist_bandTwist bandTwist_zero)

noncomputable section

namespace ComparisonTheorems.Walker

/-- The class of a loop that runs `ε` times along a closed curve. -/
theorem fromPath_circleLoop_eq_zpow {X : Type*} [TopologicalSpace X] {γ γ' : C(Circle, X)} (ε : ℤˣ)
    (h : ∀ z, γ' z = γ (z ^ (ε : ℤ))) (h1 : γ 1 = γ' 1) :
    fromPath (Path.Homotopic.Quotient.mk ((circleLoop γ').cast h1 h1)) =
      circleClass γ ^ (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [Units.val_one, zpow_one]
    refine congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t => ?_))
    show γ' _ = γ _
    rw [h, Units.val_one, zpow_one]
  · rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
    have : (circleLoop γ').cast h1 h1 = (circleLoop γ).symm := by
      refine Path.ext (funext fun t => ?_)
      show γ' _ = γ _
      rw [h, Units.val_neg, Units.val_one, zpow_neg, zpow_one, ← Circle.exp_neg]
      refine congrArg γ (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
      rw [unitInterval.coe_symm_eq]
      push_cast
      ring
    rw [this]
    rfl

/-- The map of a composite. -/
theorem mapOfEq_eq_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z} {f : C(X, Y)} {k : C(Y, Z)} {e : C(X, Z)}
    (hf : f x = y) (hk : k y = z) (he : e x = z) (h : ∀ a, e a = k (f a))
    (a : FundamentalGroup X x) : mapOfEq e he a = mapOfEq k hk (mapOfEq f hf a) := by
  obtain rfl : e = k.comp f := ContinuousMap.ext h
  exact (DFunLike.congr_fun (mapOfEq_comp f k hf hk he) a).symm

/-- The map of the identity. -/
theorem mapOfEq_eq_self {X : Type*} [TopologicalSpace X] {x : X} {f : C(X, X)} (hf : f x = x)
    (h : ∀ a, f a = a) (a : FundamentalGroup X x) : mapOfEq f hf a = a := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext h
  exact DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel (.refl _) _) a

variable {M : Type} [TopologicalSpace M] {g : ℕ} {H₁ H₂ : Set M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {p : ↥(puncturedSurface H₁ H₂ ψ)}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) p)}

/-- The map `f` of a Heegaard surface restricts to a homeomorphism of the punctured surface that
changes the slopes of a handlebody by `φ`. -/
def MovesSlopes (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) p))
    (f : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) (φ : (Fin g → ℤ × ℤ) → Fin g → ℤ × ℤ) : Prop :=
  ∃ (r : ↥(puncturedSurface H₁ H₂ ψ) ≃ₜ ↥(puncturedSurface H₁ H₂ ψ)) (hr : r p = p),
    (∀ y, (r y : M) = f ⟨y, y.2.1⟩) ∧
      ∀ s a, c.lift (slopeWord s) (mapOfEq (r : C(_, _)) hr a) = c.lift (slopeWord (φ s)) a

/-- The identity. -/
theorem movesSlopes_id : MovesSlopes c id id :=
  ⟨Homeomorph.refl _, rfl, fun _ => rfl, fun s a => by
    exact congrArg _ (mapOfEq_eq_self _ (fun _ => rfl) a)⟩

/-- Composites. -/
theorem MovesSlopes.comp {f f' : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {φ φ' : (Fin g → ℤ × ℤ) → Fin g → ℤ × ℤ}
    (h : MovesSlopes c f φ) (h' : MovesSlopes c f' φ') : MovesSlopes c (f ∘ f') (φ' ∘ φ) := by
  obtain ⟨r, hr, hf, ha⟩ := h
  obtain ⟨r', hr', hf', ha'⟩ := h'
  refine ⟨r'.trans r, by simp [hr, hr'], fun y => ?_, fun s a => ?_⟩
  · show (r (r' y) : M) = _
    rw [hf]
    exact congrArg (fun z => (f z : M)) (Subtype.ext (hf' y))
  · rw [comp_apply, ← ha', ← ha]
    exact congrArg _ (mapOfEq_eq_comp hr' hr _ (fun _ => rfl) a)

/-- Inverses. -/
theorem MovesSlopes.symm {f f' : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {φ φ' : (Fin g → ℤ × ℤ) → Fin g → ℤ × ℤ}
    (h : MovesSlopes c f φ) (hf' : LeftInverse f' f) (hφ : RightInverse φ' φ) :
    MovesSlopes c f' φ' := by
  obtain ⟨r, hr, hf, ha⟩ := h
  have hr' : r.symm p = p := (r.symm_apply_eq).2 hr.symm
  refine ⟨r.symm, hr', fun y => ?_, fun s a => ?_⟩
  · obtain ⟨x, rfl⟩ := r.surjective y
    rw [r.symm_apply_apply]
    have : (⟨(r x : M), (r x).2.1⟩ : ↥(H₁ ∩ H₂)) = f ⟨x, x.2.1⟩ := Subtype.ext (hf x)
    rw [this, hf']
  · have h := ha (φ' s) (mapOfEq (r.symm : C(_, _)) hr' a)
    rw [hφ] at h
    rw [← h]
    let R : C(↥(puncturedSurface H₁ H₂ ψ), ↥(puncturedSurface H₁ H₂ ψ)) := r
    let R' : C(↥(puncturedSurface H₁ H₂ ψ), ↥(puncturedSurface H₁ H₂ ψ)) := r.symm
    have hRR : (R.comp R') p = p := r.apply_symm_apply p
    exact congrArg _ ((mapOfEq_eq_comp (f := R') (k := R) hr' hr hRR (fun _ => rfl) a).symm.trans
      (mapOfEq_eq_self hRR r.apply_symm_apply a))

/-- The slope of the handle `j` moved by `n` transvections along `d`. -/
def transvect (j : Fin g) (d : ℤ × ℤ) (n : ℤ) (s : Fin g → ℤ × ℤ) : Fin g → ℤ × ℤ :=
  update s j (s j + (n * bracket (s j) d) • d)

/-- Transvections along one class add up. -/
theorem transvect_transvect (j : Fin g) (d : ℤ × ℤ) (m n : ℤ) (s : Fin g → ℤ × ℤ) :
    transvect j d m (transvect j d n s) = transvect j d (m + n) s := by
  simp only [transvect, update_self, update_idem]
  congr 1
  ext <;> simp [bracket] <;> ring

/-- No transvection. -/
theorem transvect_zero (j : Fin g) (d : ℤ × ℤ) (s : Fin g → ℤ × ℤ) : transvect j d 0 s = s := by
  simp [transvect]

variable {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} {j : Fin g} {d : ℤ × ℤ}

/-- The twists of a band by any number of turns. -/
theorem movesSlopes_bandTwist (hb : Injective b)
    (h : MovesSlopes c (bandTwist b 1) (transvect j d 1)) (n : ℤ) :
    MovesSlopes c (bandTwist b n) (transvect j d n) := by
  have hadd : ∀ m n, (bandTwist b m ∘ bandTwist b n : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)) =
    bandTwist b (m + n) := fun m n => funext (bandTwist_bandTwist hb m n)
  have hadd' : ∀ m n, transvect j d m ∘ transvect j d n = transvect j d (m + n) :=
    fun m n => funext (transvect_transvect j d m n)
  have h' : MovesSlopes c (bandTwist b (-1)) (transvect j d (-1)) :=
    h.symm (fun x => by rw [bandTwist_bandTwist hb]; exact bandTwist_zero hb x) fun s => by
      rw [transvect_transvect]; exact transvect_zero j d s
  induction n using Int.induction_on with
  | zero =>
    rw [show bandTwist b 0 = id from funext (bandTwist_zero hb),
      show transvect j d 0 = id from funext (transvect_zero j d)]
    exact movesSlopes_id
  | succ n ih =>
    have := ih.comp h
    rwa [hadd, hadd', add_comm 1] at this
  | pred n ih =>
    have := ih.comp h'
    rwa [hadd, hadd', add_comm (-1), ← sub_eq_add_neg] at this

omit [TopologicalSpace M] in
/-- A band with the circle run backwards twists in the other sense. -/
theorem bandTwist_inv (hb : Injective b) (n : ℤ) :
    bandTwist (fun p => b (p.1⁻¹, p.2)) n = bandTwist b (-n) := by
  have hb' : Injective fun p : Circle × Icc (0 : ℝ) 1 => b (p.1⁻¹, p.2) := fun p q h => by
    have := hb h
    simp only [Prod.mk.injEq, inv_inj] at this
    exact Prod.ext this.1 this.2
  funext x
  by_cases hx : x ∈ range b
  · obtain ⟨p, rfl⟩ := hx
    have hp : b p = (fun p : Circle × Icc (0 : ℝ) 1 => b (p.1⁻¹, p.2)) (p.1⁻¹, p.2) := by simp
    rw [bandTwist, bandTwist, hb.extend_apply, hp, hb'.extend_apply]
    simp only [comp_apply, Surface.AnnulusTwist.twist_apply, mul_inv_rev, inv_inv]
    congr 2
    rw [← Circle.exp_neg, mul_comm]
    push_cast
    congr 2
    ring
  · rw [bandTwist, bandTwist, extend_apply' _ _ _ hx, extend_apply']
    rintro ⟨p, hp⟩
    exact hx ⟨_, hp⟩

/-- The sense of a band can be chosen. -/
theorem exists_movesSlopes_one (hb : IsEmbedding b) {k ε : ℤˣ}
    (h : MovesSlopes c (bandTwist b k) (transvect j d ε)) :
    ∃ b' : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂), IsEmbedding b' ∧ range b' = range b ∧
      MovesSlopes c (bandTwist b' 1) (transvect j d 1) := by
  have h1 : MovesSlopes c (bandTwist b (k * ε : ℤˣ)) (transvect j d 1) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h
    · refine h.symm (fun x => ?_) fun s => ?_
      · rw [bandTwist_bandTwist hb.injective]
        simpa using bandTwist_zero hb.injective x
      · rw [transvect_transvect]
        simpa using transvect_zero j d s
  rcases Int.units_eq_one_or (k * ε) with e | e
  · exact ⟨b, hb, rfl, by simpa [e] using h1⟩
  · let i : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
      (Homeomorph.inv Circle).prodCongr (Homeomorph.refl _)
    refine ⟨b ∘ i, hb.comp i.isEmbedding, i.surjective.range_comp b, ?_⟩
    rw [show bandTwist (b ∘ i) 1 = bandTwist b (-1) from bandTwist_inv hb.injective 1]
    simpa [e] using h1

/-- **The band of a handle.**  On the punctured surface of a disc chart, with a basis whose product
of commutators is the boundary circle, some band twists the handle `j` along the class `d`. -/
theorem exists_band_puncturedSurface [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hψ : IsDiscChart o H₁ H₂ ψ)
    {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))} (hℓ : ∀ z, (ℓ z : M) = boundaryLoop ψ z)
    {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) (ℓ 1))}
    (hc : commutatorWord c = circleClass ℓ) (j : Fin g) {d : ℤ × ℤ} (hd : IsCoprime d.1 d.2) :
    ∃ b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂), IsEmbedding b ∧
      (∀ p, (b p : M) ∈ puncturedSurface H₁ H₂ ψ) ∧
      MovesSlopes c (bandTwist b 1) (transvect j d 1) := by
  have : NeZero g := ⟨by have := j.2; omega⟩
  -- the model surface with its band
  obtain ⟨W, -, hW⟩ := exists_isOfType_one_circle g
  have := hW.t2Space
  have := hW.compactSpace
  obtain ⟨x₀, hx₀⟩ := (isPathConnected_boundary_model_of_isOfType hW).nonempty
  obtain ⟨μ, γ, hγ1, hγi, hγr, hμ, ⟨B⟩⟩ := exists_baseBand W.orientation hW hx₀
  -- the punctured surface as the model surface
  obtain ⟨D, hD, hDc, hmem⟩ := exists_surfaceDisc hψ
  have hγb : ∀ z, ¬ Surface.IsPlanarAt (γ z) := fun z hz => by
    have := hγr ▸ mem_range_self z
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at this
    exact this hz
  obtain ⟨Hh, ε, hHh⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles
    (k := 1) (m := 0) hW (γ := fun _ => γ) (fun _ => γ.continuous) (fun _ => hγi)
    (fun _ z => hγb z) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    hs.nonempty_homeomorph_inter_standard (E := fun _ => D) (fun _ => hD)
    fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  have hU : (⋃ _j : Fin (1 + 0), D '' Metric.ball 0 1) = D '' Metric.ball 0 1 :=
    haveI : Nonempty (Fin (1 + 0)) := ⟨0⟩
    iUnion_const _
  let eP : ↥(⋃ _j : Fin (1 + 0), D '' Metric.ball 0 1)ᶜ ≃ₜ ↥(puncturedSurface H₁ H₂ ψ) :=
    { toFun := fun x => ⟨x.1.1, (hmem x.1).1 fun h => x.2 (hU.symm.subset h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => (hmem ⟨x.1, x.2.1⟩).2 x.2 (hU.subset h)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let Θ : W.carrier ≃ₜ ↥(puncturedSurface H₁ H₂ ψ) := Hh.trans eP
  have hΘγ : ∀ z, Θ (γ z) = ℓ (z ^ ((ε 0 : ℤˣ) : ℤ)) := fun z => Subtype.ext
    (((congrArg Subtype.val (hHh 0 z)).trans (hDc _)).trans (hℓ _).symm)
  have hx : Θ x₀ = ℓ 1 := by rw [← hγ1, hΘγ, one_zpow]
  let T : C(W.carrier, ↥(puncturedSurface H₁ H₂ ψ)) := Θ
  let Θe := MulEquiv.ofBijective (mapOfEq T hx) (bijective_mapOfEq_of_homotopicRel T Θ.symm hx
    (Θ.symm_apply_eq.2 hx.symm) (Θ.symm_comp_toContinuousMap ▸ .refl _)
    (Θ.toContinuousMap_comp_symm ▸ .refl _))
  -- the twist of the model that moves the handle
  obtain ⟨E, x, hE, hEs⟩ := exists_handleFree_slopeWord c (ε 0) j hd
  have hμ' : Θe.trans E (fromPath (Path.Homotopic.Quotient.mk
      ((circleLoop γ).cast hγ1.symm hγ1.symm))) = Surface.surfaceRelator g := by
    rw [← hE, hc]
    refine congrArg E (Eq.trans ?_ (fromPath_circleLoop_eq_zpow (γ := ℓ)
      (γ' := T.comp γ) (ε 0) hΘγ (by rw [← hx, ← hγ1]; rfl)))
    show mapOfEq T hx _ = _
    rw [mapOfEq_apply]
    rfl
  obtain ⟨bS, f, hf, k, hbc, hbi, hfb, hfo, hact⟩ :=
    exists_band_conj hW B hγ1 hγi hγr hμ (Θe.trans E) hμ' x
  -- the band on the punctured surface
  let b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂) := fun p => ⟨Θ (bS p), (Θ (bS p)).2.1⟩
  have hb : IsEmbedding b := by
    have h1 : Continuous fun p => (Θ (bS p) : M) :=
      continuous_subtype_val.comp (Θ.continuous.comp hbc)
    exact ((h1.subtype_mk _).isClosedEmbedding fun p q h => hbi (Θ.injective
      (Subtype.ext (congrArg (fun y : ↥(H₁ ∩ H₂) => (y : M)) h)))).isEmbedding
  let r : ↥(puncturedSurface H₁ H₂ ψ) ≃ₜ ↥(puncturedSurface H₁ H₂ ψ) := Θ.symm.trans (f.trans Θ)
  have hr : r (ℓ 1) = ℓ 1 := by simp [r, ← hx, hf]
  let R : C(↥(puncturedSurface H₁ H₂ ψ), ↥(puncturedSurface H₁ H₂ ψ)) := r
  let f' : C(W.carrier, W.carrier) := f
  have hfx : (T.comp f') x₀ = ℓ 1 := (congrArg Θ hf).trans hx
  have hr' : ∀ a, mapOfEq R hr (mapOfEq T hx a) = mapOfEq T hx (mapOfEq f' hf a) := fun a =>
    (mapOfEq_eq_comp (f := T) (k := R) hx hr hfx
      (fun y => congrArg (fun y => Θ (f y)) (Θ.symm_apply_apply y).symm) a).symm.trans
      (mapOfEq_eq_comp (f := f') (k := T) hf hx hfx (fun _ => rfl) a)
  obtain ⟨b', hb', hbr, h'⟩ := exists_movesSlopes_one (c := c) (j := j) (d := d) hb (k := k)
    (ε := ε 0) ⟨r, hr, fun y => by
      obtain ⟨y, rfl⟩ := Θ.surjective y
      show (Θ (f (Θ.symm (Θ y))) : M) = _
      rw [Θ.symm_apply_apply]
      by_cases hy : y ∈ range bS
      · obtain ⟨p, rfl⟩ := hy
        rw [hfb]
        show _ = (bandTwist b k (b p) : M)
        rw [bandTwist, hb.injective.extend_apply]
        rfl
      · rw [hfo y hy]
        rw [bandTwist, extend_apply', id]
        rintro ⟨p, hp⟩
        exact hy ⟨p, Θ.injective (Subtype.ext (congrArg (fun y : ↥(H₁ ∩ H₂) => (y : M)) hp))⟩,
      fun s a => by
      obtain ⟨a, rfl⟩ := Θe.surjective a
      exact (congrArg _ ((hr' a).trans (E.symm_apply_apply _).symm)).trans
        ((congrArg (fun z => c.lift (slopeWord s) (E.symm z)) (hact a)).trans (hEs s _))⟩
  refine ⟨b', hb', fun p => ?_, h'⟩
  obtain ⟨q, hq⟩ := hbr ▸ mem_range_self p
  rw [← hq]
  exact (Θ (bS q)).2

end ComparisonTheorems.Walker
