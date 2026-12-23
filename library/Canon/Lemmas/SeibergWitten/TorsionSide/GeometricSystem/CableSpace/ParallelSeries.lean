/-
The series of a link exterior times the parallels of its components.
-/
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Peel
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Shear
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.PieceMeridians
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam
import Canon.Lemmas.SeibergWitten.TorsionSide.PantsSeries

/-!
# The series of a link exterior is the expansion of one fraction

Let `λ i` be the parallels of a tube of a link in the 3-sphere.  Doubling each component by a
band of two holes gives a complement on which some class is zero on the complement of the link
and on no meridian, so along the classes `c π` and `-c π` of the projection to the link, for
every `c` with no `c (λ i) = 0`, the series of that complement is one series, hence finite.  So
`∏ (λ i - 1)` times the series of the complement of the link is one polynomial for all these
classes, in particular the same for a class and its opposite.

## Main results

* `SeibergWitten.TorsionSide.exists_parallelSeries`: the polynomial.
-/

open scoped Manifold ContDiff
open Set Metric Knot SingularHomology GroupRing AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst torusAxisSnd)

noncomputable section

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- The class of a turn on the torus of an end of a link complement. -/
private abbrev turn {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)
    (γ : C(Circle, SeibergWitten.TorsionSide.Torus)) (k : Fin n) :
    (SeibergWitten.TorsionSide.linkPiece T o3).H :=
  SeibergWitten.TorsionSide.TorusManifold.classMap (SeibergWitten.TorsionSide.linkPiece T o3)
    (SingularHomology.integralH1.map
      (SeibergWitten.TorsionSide.TorusManifold.torus (SeibergWitten.TorsionSide.linkPiece T o3) k)
      (SingularHomology.integralH1.map γ SingularHomology.integralH1.circleGenerator))

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- The turn around a component is its meridian. -/
private theorem turn_snd_eq {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (k : Fin n) :
    (turn T torusAxisSnd k) = T.pieceMeridian k := by
  rw [T.pieceMeridian_eq]
  rfl

/-- A sign moves to the other side. -/
private theorem eq_units_zsmul {A : Type*} [AddCommGroup A] (σ : ℤˣ) {a b : A}
    (h : a = (σ : ℤ) • b) : b = (σ : ℤ) • a := by
  rw [h, smul_smul]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- **The classes across a peeling**: the meridian of the peeled component is the sum of the two
new ones, the parallels are carried to parallels and the fibre is a signed parallel. -/
private theorem exists_peel_turns {m : ℕ} {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁) (x : Fin m)
    (ρ : EndProfile) :
    ∃ (F₀ : EndMatching ((TorusTubes.ofTube T₁ o3).cableSpace x ρ PlanePattern.pants) Pants.piece)
      (σ : ℤˣ), (∃ ε, F₀.torusMap = TorusTubes.pantsTorusMap ε) ∧
      (∀ k, ((Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
          (Drilling.linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3)).inclH₁
            (T₁.pieceMeridian k) =
        (T₁.plugTube (Tube.PlugFamily.peel x)).pieceMeridian k.castSucc +
          if k = x then (T₁.plugTube (Tube.PlugFamily.peel x)).pieceMeridian (Fin.last m)
          else 0) ∧
      (∀ k, (turn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst k) =
        ((Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
          (Drilling.linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3)).inclH₁
            (turn T₁ torusAxisFst ((Tube.PlugFamily.peel x).idx k))) ∧
      ((Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
          (Drilling.linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3)).inclH₂
          (F₀.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) =
        (σ : ℤ) • ((Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
          (Drilling.linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3)).inclH₁
            (turn T₁ torusAxisFst x) := by
  let T₂ := T₁.plugTube (Tube.PlugFamily.peel x)
  let C := (TorusTubes.ofTube T₁ o3).cableSpace x ρ PlanePattern.pants
  let Sp := Splitting.peel T₁ o3 x
  let d := Drilling.linkPiece T₁ o3
  let d' := Drilling.linkPiece T₂ o3
  let G := Sp.gluing ρ d d'
  obtain ⟨F₀, σ, hF₀, hfib, hmer⟩ :=
    (TorusTubes.ofTube T₁ o3).exists_endMatching_pants_classes x ρ
  let ct : C(Circle, Torus) → Fin C.numEnds → C.H := fun γ e => C.classMap
    (integralH1.map (C.torus e) (integralH1.map γ integralH1.circleGenerator))
  have hold : ∀ γ (y : Fin m), y ≠ x → G.inclH₁ (turn T₁ γ y) = (turn T₂ γ y.castSucc) :=
    fun γ y hy => Sp.inclH₁_of_ne ρ d d' γ y.castSucc ⟨y, hy⟩
      (by simp [Sp, Splitting.peel, Splitting.peelEquiv, hy])
  have hin₀ : ∀ γ, G.inclH₂ (ct γ (finSumFinEquiv (Sum.inl 0))) = (turn T₂ γ x.castSucc) :=
    fun γ => Sp.inclH₂_inner ρ d d' γ x.castSucc 0
      (by simp [Sp, Splitting.peel, Splitting.peelEquiv])
  have hin₁ : ∀ γ, G.inclH₂ (ct γ (finSumFinEquiv (Sum.inl 1))) = (turn T₂ γ (Fin.last m)) :=
    fun γ => Sp.inclH₂_inner ρ d d' γ (Fin.last m) 1
      (by simp [Sp, Splitting.peel, Splitting.peelEquiv])
  have hself : ∀ γ, G.inclH₁ (turn T₁ γ x) = G.inclH₂ (ct γ
      ((TorusTubes.ofTube T₁ o3).outerEnd x ρ PlanePattern.pants)) :=
    fun γ => Sp.inclH₁_self ρ d d' γ
  set f := F₀.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)) with hf
  have hpar : ∀ e, G.inclH₂ (ct torusAxisFst e) = (σ : ℤ) • G.inclH₂ f := fun e =>
    (congrArg G.inclH₂ (hfib e)).trans (map_zsmul _ _ _)
  have hx : G.inclH₁ (turn T₁ torusAxisFst x) = (σ : ℤ) • G.inclH₂ f :=
    (hself _).trans (hpar _)
  refine ⟨F₀, σ, hF₀, fun k => ?_, fun k => ?_, ?_⟩
  · rw [← turn_snd_eq T₁ k, ← turn_snd_eq T₂ k.castSucc]
    split_ifs with hk
    · subst hk
      refine (hself _).trans ((congrArg G.inclH₂ hmer).trans ?_)
      rw [map_add, ← turn_snd_eq T₂ (Fin.last m)]
      exact congrArg₂ (· + ·) (hin₀ _) (hin₁ _)
    · rw [add_zero]
      exact hold _ k hk
  · refine Fin.lastCases ?_ (fun y => ?_) k
    · rw [Tube.PlugFamily.peel_idx_last]
      exact (hin₁ _).symm.trans ((hpar _).trans hx.symm)
    · rw [Tube.PlugFamily.peel_idx_castSucc]
      by_cases hy : y = x
      · subst hy
        exact (hin₀ _).symm.trans ((hpar _).trans hx.symm)
      · exact (hold _ y hy).symm
  · show G.inclH₂ f = (σ : ℤ) • G.inclH₁ (turn T₁ torusAxisFst x)
    exact eq_units_zsmul σ hx

/-- A class which vanishes on no parallel is admissible. -/
private theorem isAdmissible_of_parallel {m : ℕ} [NeZero m] {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁)
    (c : (linkPiece T₁ o3).H →+ ℤ) (hc : ∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) :
    (linkPiece T₁ o3).IsAdmissible c :=
  ⟨fun h => absurd (hc 0) (by rw [h, AddMonoidHom.zero_apply]; simp),
    fun i : Fin m => ⟨integralH1.map torusAxisFst integralH1.circleGenerator, hc i⟩⟩

/-- The image of a band on a fibre which is a signed parallel is a band on the parallel. -/
private theorem exists_band_on_parallel {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (i₂ : C →+ B) (s : B) (p f : C) (ν ε σ : ℤˣ) {a : B} (hf : i₂ f = (σ : ℤ) • a) :
    ∃ q : B, (single s (ν : ℤ) * mapDomain i₂ (single p (ε : ℤ) * (single f 1 - 1)) :
      AddMonoidAlgebra ℤ B) = single q ((σ * (ν * ε) : ℤˣ) : ℤ) * (single a 1 - 1) := by
  rw [← mapDomainRingHom_apply, map_mul, map_sub, map_one, mapDomainRingHom_apply,
    mapDomain_single, mapDomainRingHom_apply, mapDomain_single, hf, ← mul_assoc, single_mul_single]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨s + i₂ p, by simp⟩
  · refine ⟨s + i₂ p - a, ?_⟩
    simp only [Units.val_neg, Units.val_one, neg_one_zsmul, neg_mul, one_mul, single_neg, mul_sub,
      mul_one, single_mul_single, sub_eq_add_neg _ a, Units.val_mul, neg_add_cancel_right]
    abel

/-- A monomial with a sign as coefficient is divided out. -/
private theorem seriesAction_eq_of_mul_unit {A : Type*} [AddCommGroup A]
    {P z : AddMonoidAlgebra ℤ A}
    {q : A} {ν : ℤˣ} {f : A → ℤ} (h : seriesAction (P * single q (ν : ℤ)) f = ⇑z.coeff) :
    seriesAction P f = ⇑(single (-q) (ν : ℤ) * z).coeff := by
  rw [← seriesAction_coeff, ← h, ← Module.End.mul_apply, ← map_mul, mul_comm P, ← mul_assoc,
    single_mul_single, neg_add_cancel, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    ← AddMonoidAlgebra.one_def, one_mul]

/-- An equation across a band, projected to the piece before it. -/
private theorem seriesAction_mapDomain_of_band {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i₁ : A →+ B) (π : B →+ A) (hπ : ∀ a, π (i₁ a) = a)
    (c : A →+ ℤ) {f : A → ℤ} {g : B → ℤ} (hf : IsFiniteBelow c f)
    (hg : IsFiniteBelow (c.comp π) g) {w : AddMonoidAlgebra ℤ B}
    (hband : g = seriesAction w (mapSeries i₁ f))
    {R z : AddMonoidAlgebra ℤ B} (hR : seriesAction R g = ⇑z.coeff) :
    seriesAction (mapDomain π R * mapDomain π w) f = ⇑(mapDomain π z).coeff := by
  have hf' : IsFiniteBelow (fun a => (c.comp π) (i₁ a)) f := by
    simpa only [AddMonoidHom.comp_apply, hπ] using hf
  have hf₁ : IsFiniteBelow (c.comp π) (mapSeries i₁ f) := hf'.mapSeries
  have hback : mapSeries π (mapSeries i₁ f) = f := by
    have hid : (fun a => π (i₁ a)) = id := funext hπ
    rw [mapSeries_comp fun a => ?_, hid, mapSeries_id]
    rw [hid]
    exact hf.finite_fibre_of_factor (π := id) (ψ := c) a
  rw [← mapSeries_coeff, ← hR, mapSeries_seriesAction hg, hband, mapSeries_seriesAction hf₁,
    hback, map_mul, Module.End.mul_apply]

/-- An equation with the factors of the other components after a band gives one before it. -/
private theorem seriesAction_insert_band {A B κ κ' : Type*} [AddCommGroup A] [AddCommGroup B]
    (ι : A →+ B) (π : B →+ A) (hπι : ∀ a, π (ι a) = a) (c : A →+ ℤ) {f : A → ℤ} {g : B → ℤ}
    (hf : IsFiniteBelow c f) (hg : IsFiniteBelow (c.comp π) g) {q : B} {ν : ℤˣ} {a : A}
    (hband : g = seriesAction (single q (ν : ℤ) * (single (ι a) 1 - 1)) (mapSeries ι f))
    {t : Finset κ'} {s : Finset κ} {e : κ ↪ κ'} (ht : t = s.map e) {u : κ' → B} {v : κ → A}
    (huv : ∀ k ∈ s, π (u (e k)) = v k) {z : AddMonoidAlgebra ℤ B}
    (hR : seriesAction (∏ k ∈ t, (single (u k) 1 - 1)) g = ⇑z.coeff) :
    seriesAction ((single a 1 - 1) * ∏ k ∈ s, (single (v k) 1 - 1)) f =
      ⇑(single (-(π q)) (ν : ℤ) * mapDomain π z).coeff := by
  subst ht
  have key := seriesAction_mapDomain_of_band ι π hπι c hf hg hband hR
  have hw : mapDomain π (∏ k ∈ s.map e, (single (u k) (1 : ℤ) - 1)) *
      mapDomain π (single q (ν : ℤ) * (single (ι a) 1 - 1)) =
      (single a 1 - 1) * (∏ k ∈ s, (single (v k) 1 - 1)) * single (π q) (ν : ℤ) := by
    have hp : mapDomainRingHom ℤ π (∏ k ∈ s.map e, (single (u k) (1 : ℤ) - 1)) =
        ∏ k ∈ s, (single (v k) 1 - 1) := by
      rw [map_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, huv k hk]
    rw [mapDomainRingHom_apply] at hp
    rw [hp, ← mapDomainRingHom_apply, map_mul, map_sub, map_one, mapDomainRingHom_apply,
      mapDomain_single, mapDomainRingHom_apply, mapDomain_single, hπι]
    ring
  rw [hw] at key
  exact seriesAction_eq_of_mul_unit key

variable {K : Comparison} {J : Valuation (geometricSystem K)}
  (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
    [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
      ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
      ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
        K.IsGlueComparison b b₂ bM f s σ)
  (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
    (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
      φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
      ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
        ⇑(single e (ε : ℤ) *
          (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
          AddMonoidAlgebra ℤ ℤ).coeff)

/-- The series of the complement is finite below along a class vanishing on no parallel. -/
private theorem isFiniteBelow_series_parallel {m : ℕ} [NeZero m] {L₁ : Link (𝓡 3) S3 m}
    (T₁ : Tube L₁) (ψ : Fin m → TorusDiffeomorph) (b : K.Base ((linkPiece T₁ o3).reparam ψ))
    (c : (linkPiece T₁ o3).H →+ ℤ) (hc : ∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) :
    IsFiniteBelow c (J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) c) :=
  J.isFiniteBelow (E := K.piece ((linkPiece T₁ o3).reparam ψ) b) (α := c)
    ((TorusManifold.isAdmissible_reparam_iff (linkPiece T₁ o3) ψ c).2
      (isAdmissible_of_parallel T₁ c hc))

open Classical in
/-- Where a class zero on the parallels vanishes on no meridian the series is a polynomial. -/
private theorem exists_series_of_forall_ne_zero {m : ℕ} [NeZero m] {L₁ : Link (𝓡 3) S3 m}
    (T₁ : Tube L₁) (ψ : Fin m → TorusDiffeomorph) (b : K.Base ((linkPiece T₁ o3).reparam ψ))
    (χ : (linkPiece T₁ o3).H →+ ℤ) (hχp : ∀ i : Fin m, χ (turn T₁ torusAxisFst i) = 0)
    (hr : (Finset.univ.filter fun i => χ (T₁.pieceMeridian i) = 0).card = 0) :
    ∃ z : AddMonoidAlgebra ℤ (linkPiece T₁ o3).H, ∀ c : (linkPiece T₁ o3).H →+ ℤ,
      (∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) →
      seriesAction (∏ i with χ (T₁.pieceMeridian i) = 0,
          (single (turn T₁ torusAxisFst i) 1 - 1))
        (J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) c) = ⇑z.coeff := by
  rw [Finset.card_eq_zero] at hr
  have hne : ∀ i, χ (T₁.pieceMeridian i) ≠ 0 := fun i h =>
    Finset.eq_empty_iff_forall_notMem.1 hr i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  have hadm := (TorusManifold.isAdmissible_reparam_iff _ ψ χ).2
    (T₁.isAdmissible_of_pieceMeridian χ hne)
  by_cases hgood : ∃ c : (linkPiece T₁ o3).H →+ ℤ, ∀ i, c (turn T₁ torusAxisFst i) ≠ 0
  swap
  · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ hgood⟩
  obtain ⟨c₀, hc₀⟩ := hgood
  set S := J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) χ
  have hadmc : ∀ c : (linkPiece T₁ o3).H →+ ℤ, (∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) →
      ((linkPiece T₁ o3).reparam ψ).IsAdmissible c :=
    fun c hc => (TorusManifold.isAdmissible_reparam_iff (linkPiece T₁ o3) ψ c).2
      (isAdmissible_of_parallel T₁ c hc)
  have hseg : ∀ c : (linkPiece T₁ o3).H →+ ℤ, (∀ k : Fin m, c (turn T₁ torusAxisFst k) ≠ 0) →
      ∀ i j : ℕ, i ≠ 0 ∨ j ≠ 0 → ((linkPiece T₁ o3).reparam ψ).IsAdmissible (i • c + j • χ) := by
    intro c hc i j hij
    refine (TorusManifold.isAdmissible_reparam_iff (linkPiece T₁ o3) ψ (i • c + j • χ)).2 ?_
    rcases eq_or_ne i 0 with rfl | hi
    · refine T₁.isAdmissible_of_pieceMeridian _ fun k => ?_
      have hj : j ≠ 0 := hij.resolve_left fun h => h rfl
      rw [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, zero_nsmul,
        zero_add]
      exact smul_ne_zero hj (hne k)
    · refine isAdmissible_of_parallel T₁ _ fun k => ?_
      rw [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, hχp k,
        nsmul_zero, add_zero]
      exact smul_ne_zero hi (hc k)
  have hS : ∀ c : (linkPiece T₁ o3).H →+ ℤ, (∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) →
      J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) c = S := fun c hc =>
    J.series_eq (E := K.piece ((linkPiece T₁ o3).reparam ψ) b) (α := c) (β := χ) (hseg c hc)
  have hneg : ∀ i, (-c₀) (turn T₁ torusAxisFst i) ≠ 0 := fun i => by simpa using hc₀ i
  have hfin : (Function.support S).Finite := by
    have h1 := J.isFiniteBelow (E := K.piece ((linkPiece T₁ o3).reparam ψ) b) (α := c₀)
      (hadmc c₀ hc₀) 0
    have h2 := J.isFiniteBelow (E := K.piece ((linkPiece T₁ o3).reparam ψ) b) (α := -c₀)
      (hadmc (-c₀) hneg) 0
    rw [hS c₀ hc₀] at h1
    rw [hS _ hneg] at h2
    refine (h1.union h2).subset fun y hy => ?_
    rcases le_total (c₀ y) 0 with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, show -(c₀ y) ≤ 0 by linarith⟩
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite S hfin), fun c hc => ?_⟩
  rw [hr, Finset.prod_empty, map_one, Module.End.one_apply, hS c hc]
  rfl

/-- The series of a piece glued, in other coordinates of the tori, with a polynomial factor. -/
private theorem series_eq_of_glued_polynomial {E₁ C M : TorusManifold} (G : TorusGluing E₁ C M)
    (ψ₁ : Fin E₁.numEnds → TorusDiffeomorph) (ψ₂ : Fin C.numEnds → TorusDiffeomorph)
    {b : K.Base (E₁.reparam ψ₁)} {b₂ : K.Base (C.reparam ψ₂)}
    {bM : K.Base (M.reparam (G.glueCoordinates ψ₁ ψ₂))} {s : M.H} {σ : ℤˣ}
    (hG : K.IsGlueComparison b b₂ bM (G.reparam ψ₁ ψ₂) s σ) (φ : M.H →+ ℤ)
    (h₁ : E₁.IsAdmissible (φ.comp G.inclH₁)) (h₂ : C.IsAdmissible (φ.comp G.inclH₂))
    {Q : AddMonoidAlgebra ℤ C.H}
    (hQ : J.series (K.piece (C.reparam ψ₂) b₂) (φ.comp G.inclH₂) = ⇑Q.coeff) :
    J.series (K.piece (M.reparam (G.glueCoordinates ψ₁ ψ₂)) bM) φ =
      seriesAction (single s (σ : ℤ) * mapDomain G.inclH₂ Q)
        (mapSeries G.inclH₁ (J.series (K.piece (E₁.reparam ψ₁) b) (φ.comp G.inclH₁))) := by
  have h₁' : (E₁.reparam ψ₁).IsAdmissible (φ.comp G.inclH₁) :=
    (TorusManifold.isAdmissible_reparam_iff E₁ ψ₁ _).2 h₁
  have h₂' : (C.reparam ψ₂).IsAdmissible (φ.comp G.inclH₂) :=
    (TorusManifold.isAdmissible_reparam_iff C ψ₂ _).2 h₂
  have h := J.series_glue (E₁ := K.piece (E₁.reparam ψ₁) b) (E₂ := K.piece (C.reparam ψ₂) b₂)
    (M := K.piece (M.reparam (G.glueCoordinates ψ₁ ψ₂)) bM) ⟨G.reparam ψ₁ ψ₂, s, σ, hG⟩ φ h₁' h₂'
  refine h.trans ?_
  show seriesAction (single s (σ : ℤ)) (mapSeries (G.inclH₁.coprod G.inclH₂)
    (prodSeries (J.series (K.piece (E₁.reparam ψ₁) b) (φ.comp G.inclH₁))
      (J.series (K.piece (C.reparam ψ₂) b₂) (φ.comp G.inclH₂)))) = _
  rw [hQ]
  exact (congrArg (seriesAction (single s (σ : ℤ)))
    (mapSeries_coprod_prodSeries_coeff G.inclH₁ G.inclH₂ (ψ := φ)
      (J.isFiniteBelow (E := K.piece (E₁.reparam ψ₁) b) (α := φ.comp G.inclH₁) h₁') Q)).trans
    (by rw [map_mul, Module.End.mul_apply])

include hpants in
/-- The series of a piece matched with the pair of pants times a circle. -/
private theorem exists_series_of_matching {C : TorusManifold}
    (ψ₂ : Fin C.numEnds → TorusDiffeomorph) (F : EndMatching (C.reparam ψ₂) Pants.piece)
    (hF : ∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) (b₂ : K.Base (C.reparam ψ₂)) :
    ∃ (p : C.H) (ε : ℤˣ), ∀ φ : C.H →+ ℤ,
      φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
      C.IsAdmissible φ ∧ J.series (K.piece (C.reparam ψ₂) b₂) φ =
        ⇑(single p (ε : ℤ) *
          (single (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) 1 - 1) :
          AddMonoidAlgebra ℤ C.H).coeff := by
  let eC := F.homologyEquiv.trans Pants.homologyEquiv
  have hadmC : ∀ α : (C.reparam ψ₂).H →+ ℤ,
      (α (eC.symm (1, 0, 0)) ≠ 0 ∨ α (eC.symm (0, 0, 1)) ≠ 0) →
      (α (eC.symm (0, 1, 0)) ≠ 0 ∨ α (eC.symm (0, 0, 1)) ≠ 0) →
      (α (eC.symm (1, 1, 0)) ≠ 0 ∨ α (eC.symm (0, 0, 1)) ≠ 0) →
      (C.reparam ψ₂).IsAdmissible α := fun α h0 h1 h2 => by
    have h' := (F.isAdmissible_comp_iff (α.comp F.homologyEquiv.symm.toAddMonoidHom)).2
      (Pants.isAdmissible_of_ne_zero _ h0 h1 h2)
    have e : (α.comp F.homologyEquiv.symm.toAddMonoidHom).comp (TorusManifold.mapH F.map) =
        α := AddMonoidHom.ext fun y => congrArg α (F.homologyEquiv.symm_apply_apply y)
    exact e ▸ h'
  have hgen : ∀ φ : (C.reparam ψ₂).H →+ ℤ, φ (eC.symm (0, 0, 1)) = 1 → ∃ (e : ℤ) (η : ℤˣ),
      J.valueAlong (K.piece (C.reparam ψ₂) b₂) φ =
        ⇑(single e (η : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff := fun φ hφ => by
    replace hφ : φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) = 1 := hφ
    obtain ⟨e, η, h⟩ := hpants _ F hF b₂ φ (hφ.symm ▸ one_ne_zero)
    exact ⟨e, η, h.trans (congrArg (fun a : ℤ => ⇑(single e (η : ℤ) * (single a 1 - 1) :
      AddMonoidAlgebra ℤ ℤ).coeff) hφ)⟩
  obtain ⟨p, ε, hband⟩ := Valuation.exists_series_eq_of_pants (J := J)
    (P := K.piece (C.reparam ψ₂) b₂) eC hadmC hgen
  exact ⟨p, ε, fun φ hφ => ⟨(TorusManifold.isAdmissible_reparam_iff C ψ₂ φ).1
    (hadmC φ (Or.inr hφ) (Or.inr hφ) (Or.inr hφ)), hband φ hφ⟩⟩

include hglue hpants in
/-- **A band on the series**: across a peeling the series of the new piece, along a class of the
old one projected, is that of the old one times a monomial times the parallel less one. -/
private theorem exists_peel_equation {m : ℕ} [NeZero m] {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁)
    (x : Fin m) (ρ : EndProfile) (ψ : Fin m → TorusDiffeomorph)
    (hψ : ∀ k y z, ψ k (y * z) = ψ k y * ψ k z) (b : K.Base ((linkPiece T₁ o3).reparam ψ)) :
    ∃ (ψ' : Fin (m + 1) → TorusDiffeomorph)
      (bM : K.Base ((linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).reparam ψ'))
      (ι : (linkPiece T₁ o3).H →+ (linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).H)
      (q : (linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).H) (ν : ℤˣ),
      (∀ k y z, ψ' k (y * z) = ψ' k y * ψ' k z) ∧
      (∀ k, ι (T₁.pieceMeridian k) =
        (T₁.plugTube (Tube.PlugFamily.peel x)).pieceMeridian k.castSucc +
          if k = x then (T₁.plugTube (Tube.PlugFamily.peel x)).pieceMeridian (Fin.last m)
          else 0) ∧
      (∀ k : Fin (m + 1), (turn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst k) =
        ι (turn T₁ torusAxisFst ((Tube.PlugFamily.peel x).idx k))) ∧
      ∀ (φ : (linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).H →+ ℤ)
        (c : (linkPiece T₁ o3).H →+ ℤ), φ.comp ι = c →
        (∀ k : Fin m, c (turn T₁ torusAxisFst k) ≠ 0) →
        J.series (K.piece ((linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).reparam ψ') bM) φ =
          seriesAction (single q (ν : ℤ) * (single (ι (turn T₁ torusAxisFst x)) 1 - 1))
            (mapSeries ι (J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) c)) := by
  obtain ⟨F₀, σ, ⟨εF, hεF⟩, hmer, hpar, hfib⟩ := exists_peel_turns T₁ x ρ
  let T₂ := T₁.plugTube (Tube.PlugFamily.peel x)
  let G := (Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
    (Drilling.linkPiece T₂ o3)
  let C := (TorusTubes.ofTube T₁ o3).cableSpace x ρ PlanePattern.pants
  let ψ₂ : Fin C.numEnds → TorusDiffeomorph := fun _ => Diffeomorph.refl _ Torus ∞
  let ψ' : Fin (m + 1) → TorusDiffeomorph := G.glueCoordinates ψ ψ₂
  have hψ' : ∀ k y z, ψ' k (y * z) = ψ' k y * ψ' k z := by
    intro k y z
    show G.glueCoordinates ψ ψ₂ k (y * z) =
      G.glueCoordinates ψ ψ₂ k y * G.glueCoordinates ψ ψ₂ k z
    simp only [TorusGluing.glueCoordinates]
    rcases G.endEquiv.symm k with e | e
    exacts [hψ _ y z, rfl]
  let F : EndMatching (C.reparam ψ₂) Pants.piece :=
    { diffeo := F₀.diffeo
      preserves := F₀.preserves
      ends := F₀.ends
      torusMap := F₀.torusMap
      diffeo_torusEnd := fun i q s hs => F₀.diffeo_torusEnd i q s hs }
  have : PathConnectedSpace S3 :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          exact_mod_cast Nat.one_lt_ofNat) _ zero_le_one)
  have : PathConnectedSpace (C.reparam ψ₂).carrier :=
    F.diffeo.symm.surjective.pathConnectedSpace F.diffeo.symm.continuous
  have : PathConnectedSpace ((linkPiece T₂ o3).reparam ψ').carrier :=
    pathConnectedSpace_linkPiece T₂ o3
  obtain ⟨b₂, bM, s, σG, hG⟩ := hglue (G.reparam ψ ψ₂) rfl
    (fun k y z => hψ _ y z) F ⟨εF, hεF⟩ b
  obtain ⟨p, ε, hband⟩ := exists_series_of_matching hpants ψ₂ F ⟨εF, hεF⟩ b₂
  obtain ⟨q, hq⟩ := exists_band_on_parallel G.inclH₂ (s : (linkPiece T₂ o3).H) p _ σG ε σ hfib
  refine ⟨ψ', bM, G.inclH₁, q, σ * (σG * ε), hψ', hmer, hpar, ?_⟩
  rintro φ c rfl hφ
  have hfib' : (φ.comp G.inclH₂)
      (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 := by
    show φ (G.inclH₂ (F₀.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) ≠ 0
    rw [show φ (G.inclH₂ _) = φ ((σ : ℤ) • _) from congrArg φ hfib, map_zsmul]
    exact mul_ne_zero σ.ne_zero (hφ x)
  have h := series_eq_of_glued_polynomial G ψ ψ₂ hG φ
    (isAdmissible_of_parallel T₁ (φ.comp G.inclH₁) hφ) (hband _ hfib').1 (hband _ hfib').2
  exact h.trans (congrArg (fun w => seriesAction w _) hq)

include hglue hpants in
open Classical in
/-- One band: if the polynomial exists wherever a class zero on the parallels vanishes on `r`
meridians, it does where one does so on `r + 1`. -/
private theorem exists_series_succ {r : ℕ}
    (ih : ∀ {m' : ℕ} [NeZero m'] {L₂ : Link (𝓡 3) S3 m'} (T₂ : Tube L₂)
      (ψ' : Fin m' → TorusDiffeomorph), (∀ k y z, ψ' k (y * z) = ψ' k y * ψ' k z) →
      ∀ (bM : K.Base ((linkPiece T₂ o3).reparam ψ')) (χ' : (linkPiece T₂ o3).H →+ ℤ),
      (∀ i : Fin m', χ' (turn T₂ torusAxisFst i) = 0) →
      (Finset.univ.filter fun i => χ' (T₂.pieceMeridian i) = 0).card = r →
    ∃ z : AddMonoidAlgebra ℤ (linkPiece T₂ o3).H, ∀ c : (linkPiece T₂ o3).H →+ ℤ,
      (∀ i : Fin m', c (turn T₂ torusAxisFst i) ≠ 0) →
      seriesAction (∏ i with χ' (T₂.pieceMeridian i) = 0,
          (single (turn T₂ torusAxisFst i) 1 - 1))
        (J.series (K.piece ((linkPiece T₂ o3).reparam ψ') bM) c) = ⇑z.coeff)
    {m : ℕ} [NeZero m] {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁)
    (ψ : Fin m → TorusDiffeomorph) (hψ : ∀ k y z, ψ k (y * z) = ψ k y * ψ k z)
    (b : K.Base ((linkPiece T₁ o3).reparam ψ))
    (χ : (linkPiece T₁ o3).H →+ ℤ) (hχp : ∀ i : Fin m, χ (turn T₁ torusAxisFst i) = 0)
    (hr : (Finset.univ.filter fun i => χ (T₁.pieceMeridian i) = 0).card = r + 1) :
    ∃ z : AddMonoidAlgebra ℤ (linkPiece T₁ o3).H, ∀ c : (linkPiece T₁ o3).H →+ ℤ,
      (∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) →
      seriesAction (∏ i with χ (T₁.pieceMeridian i) = 0,
          (single (turn T₁ torusAxisFst i) 1 - 1))
        (J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) c) = ⇑z.coeff := by
  obtain ⟨x, hx⟩ : (Finset.univ.filter fun i => χ (T₁.pieceMeridian i) = 0).Nonempty :=
    Finset.card_pos.1 (by omega)
  have hx₀ := (Finset.mem_filter.1 hx).2
  obtain ⟨ρ⟩ := EndProfile.nonempty
  obtain ⟨ψ', bM, ι, q, ν, hψ', hmer, hpar, hband⟩ :=
    exists_peel_equation hglue hpants T₁ x ρ ψ hψ b
  obtain ⟨π, hπ⟩ := (T₁.plugTube (Tube.PlugFamily.peel x)).exists_hom_pieceMeridian
    (Fin.snoc (fun k => T₁.pieceMeridian k) 0 : Fin (m + 1) → (linkPiece T₁ o3).H)
  obtain ⟨χ', hχ'⟩ := (T₁.plugTube (Tube.PlugFamily.peel x)).exists_hom_pieceMeridian
    (Fin.snoc (fun k => if k = x then 1 else χ (T₁.pieceMeridian k)) (-1) : Fin (m + 1) → ℤ)
  have hπι : ∀ y, π (ι y) = y := DFunLike.congr_fun
    (show π.comp ι = AddMonoidHom.id _ from T₁.hom_ext_pieceMeridian fun k => by
      rw [AddMonoidHom.comp_apply, hmer, map_add, apply_ite π, hπ, hπ, map_zero,
        Fin.snoc_castSucc, Fin.snoc_last, ite_self, add_zero, AddMonoidHom.id_apply])
  have hχι : χ'.comp ι = χ := T₁.hom_ext_pieceMeridian fun k => by
    rw [AddMonoidHom.comp_apply, hmer, map_add, apply_ite χ', hχ', hχ', map_zero,
      Fin.snoc_castSucc, Fin.snoc_last]
    split_ifs with hk
    · rw [hk, hx₀]; norm_num
    · rw [add_zero]
  have hbad : (Finset.univ.filter
        fun k => χ' ((T₁.plugTube (Tube.PlugFamily.peel x)).pieceMeridian k) = 0) =
      ((Finset.univ.filter fun i => χ (T₁.pieceMeridian i) = 0).erase x).map
        Fin.castSuccEmb := by
    ext k
    refine Fin.lastCases ?_ (fun y => ?_) k
    · simp [hχ', Fin.castSucc_ne_last]
    · by_cases hy : y = x <;> simp [hχ', hy]
  obtain ⟨z₂, hz₂⟩ := ih (T₁.plugTube (Tube.PlugFamily.peel x)) ψ' hψ' bM χ'
    (fun k => by rw [hpar k, ← AddMonoidHom.comp_apply, hχι]; exact hχp _)
    (by rw [hbad, Finset.card_map, Finset.card_erase_of_mem hx, hr]; rfl)
  refine ⟨single (-(π q)) (ν : ℤ) * mapDomain π z₂, fun c hc => ?_⟩
  have hc₂ : ∀ k : Fin (m + 1),
      (c.comp π) (turn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst k) ≠ 0 := fun k => by
    rw [AddMonoidHom.comp_apply, hpar k, hπι]
    exact hc _
  have hc₁ : (c.comp π).comp ι = c := AddMonoidHom.ext fun y => congrArg c (hπι y)
  have hg := hband (c.comp π) c hc₁ hc
  rw [← Finset.mul_prod_erase _ _ hx]
  exact seriesAction_insert_band ι π hπι c (isFiniteBelow_series_parallel T₁ ψ b c hc)
    (isFiniteBelow_series_parallel _ ψ' bM (c.comp π) hc₂) hg hbad
    (fun k _ => ((congrArg π (hpar k.castSucc)).trans (hπι _)).trans
      (congrArg (fun i : Fin m => (turn T₁ torusAxisFst i))
        (Tube.PlugFamily.peel_idx_castSucc x k)))
    (hz₂ (c.comp π) hc₂)

include hglue hpants in
open Classical in
/-- The polynomial, for the components on whose meridians a class zero on the parallels
vanishes. -/
private theorem exists_parallelSeries_aux (r : ℕ) : ∀ {m : ℕ} [NeZero m]
    {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁) (ψ : Fin m → TorusDiffeomorph),
    (∀ k y z, ψ k (y * z) = ψ k y * ψ k z) → ∀ (b : K.Base ((linkPiece T₁ o3).reparam ψ))
    (χ : (linkPiece T₁ o3).H →+ ℤ), (∀ i : Fin m, χ (turn T₁ torusAxisFst i) = 0) →
    (Finset.univ.filter fun i => χ (T₁.pieceMeridian i) = 0).card = r →
    ∃ z : AddMonoidAlgebra ℤ (linkPiece T₁ o3).H, ∀ c : (linkPiece T₁ o3).H →+ ℤ,
      (∀ i : Fin m, c (turn T₁ torusAxisFst i) ≠ 0) →
      seriesAction (∏ i with χ (T₁.pieceMeridian i) = 0,
          (single (turn T₁ torusAxisFst i) 1 - 1))
        (J.series (K.piece ((linkPiece T₁ o3).reparam ψ) b) c) = ⇑z.coeff := by
  induction r with
  | zero => exact fun T₁ ψ _ b χ hχp hr => exists_series_of_forall_ne_zero T₁ ψ b χ hχp hr
  | succ r ih =>
    exact fun T₁ ψ hψ b χ hχp hr => exists_series_succ hglue hpants ih T₁ ψ hψ b χ hχp hr

include hglue hpants in
/-- **The series of a link exterior times its parallels** is one polynomial for every class
which vanishes on no parallel. -/
theorem exists_parallelSeries {n : ℕ} [NeZero n] {L : Link (𝓡 3) S3 n} (T : Tube L)
    (φ : Fin n → TorusDiffeomorph) (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (b : K.Base ((linkPiece T o3).reparam φ)) :
    ∃ z : AddMonoidAlgebra ℤ (linkPiece T o3).H, ∀ c : (linkPiece T o3).H →+ ℤ,
      (∀ i : Fin n, c ((linkPiece T o3).classMap (integralH1.map ((linkPiece T o3).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator))) ≠ 0) →
      IsFiniteBelow c (J.series (K.piece ((linkPiece T o3).reparam φ) b) c) ∧
      seriesAction (∏ i : Fin n, (single ((linkPiece T o3).classMap (integralH1.map
          ((linkPiece T o3).torus i) (integralH1.map torusAxisFst integralH1.circleGenerator))) 1
            - 1))
        (J.series (K.piece ((linkPiece T o3).reparam φ) b) c) = ⇑z.coeff := by
  classical
  obtain ⟨z, hz⟩ := exists_parallelSeries_aux hglue hpants _ T φ hφ b 0 (fun _ => rfl) rfl
  refine ⟨z, fun c hc => ⟨isFiniteBelow_series_parallel T φ b c hc, ?_⟩⟩
  simpa using hz c hc

end SeibergWitten.TorsionSide

end
