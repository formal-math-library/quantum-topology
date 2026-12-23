/-
The monopole counts of closed pieces read in the statements of Meng and Taubes.
-/
import Canon.Lemmas.SeibergWitten.Chambers.HalfChern
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Finite
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModelCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Counts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ClosedClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.RealClasses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SignRules

/-!
# The reading of closed pieces

On the data of the connected pieces with centres, with signs which on a closed piece are a sign of
the piece times the sign of the monopole, a closed piece diffeomorphic to `M` reads the theorems
of Meng and Taubes: the centre is twice a class, every structure has a half Chern class and each
class finitely many structures, every structure has its count, and the signed monopoles of a
class are the sums of these counts over the structures of that class.  For first homology
infinite cyclic each level is the count of one structure, up to the sign.

## Main results

* `SeibergWitten.MengTaubes.exists_invariants_reading`: first Betti number at least two.
* `SeibergWitten.MengTaubes.exists_stretchedCounts_reading`: first Betti number one.
* `SeibergWitten.MengTaubes.exists_sign_hasStretchedCount_level`: infinite cyclic homology.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology Set Module GroupRing Manifold MeasureTheory SingularHomology

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

/-- The signs of the zeros of data of closed pieces are one sign of the piece times those of the
monopoles. -/
def HasClosedSignRule (sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ) : Prop :=
  ∀ (P : TorusManifold), P.numEnds = 0 → ∃ ε : ℤˣ, ∀ (d : P.Data P.basisH)
    (p : EndSolution d.isFrame d.endField d.form d.reference) (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn P d (Quot.mk _ p) = (ε : ℤ) * monopoleSign d.isFrame p.1.1 c

/-- The signs against the chosen fields follow the closed rule. -/
theorem hasClosedSignRule_chosenSign : HasClosedSignRule fun _ d z => d.chosenSign z :=
  fun _ hP =>
    let ⟨ε, h⟩ := exists_chosenSign_mk_eq hP
    ⟨ε, fun d => h d⟩

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  {sgn : ∀ (P : TorusManifold) (d : P.Data P.basisH), d.Zero → ℤ}
  {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- **First Betti number at least two: the reading of a closed piece.** -/
theorem exists_invariants_reading
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hrule : HasClosedSignRule sgn) {P : (Comparison.ofDegree fillSign glueSign).Piece}
    (hP : P.manifold.numEnds = 0) {Φ : P.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}
    (hΦ : P.manifold.orientation.Preserves o Φ) (hb : 2 ≤ bettiNumber 1 M) :
    ∃ (m₀ : P.manifold.H) (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ),
      m₀ + m₀ = P.base.1 ∧ (∀ S, IsInvariant o S (SW S)) ∧
      (∀ S, ∃ c, IsHalfChernClass o S c) ∧
      (∀ c, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S c}.Finite) ∧
      ∀ d : P.manifold.Data P.manifold.basisH,
        (∃ ν : ℤˣ, ∀ h, mapSeries (d.relClass P.base.1) (sgn _ d) h = ν *
          ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S
            (P.manifold.homologyEquiv Φ.toHomeomorph h +
              P.manifold.homologyEquiv Φ.toHomeomorph m₀)), SW S) ∧
        ∀ S c, IsHalfChernClass o S c → SW S ≠ 0 → ∃ z,
          P.manifold.homologyEquiv Φ.toHomeomorph (d.relClass P.base.1 z) +
            P.manifold.homologyEquiv Φ.toHomeomorph m₀ = c := by
  have := P.manifold.compactSpace_of_numEnds_eq_zero hP
  have hconn := P.base.2.1
  have hn : finrank ℤ P.manifold.H ≠ 0 := fun h => by
    have h' := lift_bettiNumber_eq_lift_rank_of_linearEquiv
      (singularHomologyCongr ℤ Φ.symm.toHomeomorph 1)
    rw [show Module.rank ℤ (singularHomology ℤ 1 P.manifold.carrier) =
      bettiNumber 1 P.manifold.carrier from (bettiNumber_eq_rank ..).symm,
      bettiNumber_one_eq P.manifold.basisH, h] at h'
    rw [show bettiNumber 1 M = 0 by simpa using h'] at hb
    exact absurd hb (by simp)
  obtain ⟨x, hx⟩ := P.manifold.exists_periods P.manifold.basisH hn
  obtain ⟨d₀, -⟩ := hex P.manifold hconn x hx
  obtain ⟨m₀, hm₀⟩ := IsCentre.exists_add_self_eq P.base.2.2 hP d₀ hΦ
  have hcls : ∀ S, ∃ c, IsHalfChernClass o S c :=
    d₀.exists_isHalfChernClass_of_isCentre hP hΦ P.base.2.2
  choose c hc using hcls
  choose SW hSW using fun S => d₀.exists_isInvariant hP hΦ P.base.2.2 hm₀ hb (hc S)
  have hfib := fun c => finite_setOf_isHalfChernClass o c
  refine ⟨m₀, SW, hm₀, hSW, fun S => ⟨c S, hc S⟩, hfib, fun d => ?_⟩
  obtain ⟨ε, hε⟩ := hrule P.manifold hP
  have h := d.finsum_relClass_eq_of_isInvariant hP hΦ P.base.2.2 hm₀ (fun S => ⟨c S, hc S⟩) hfib
    hb hSW (sgn := sgn _ d) (hε d)
  exact ⟨⟨ε, h.1⟩, h.2⟩

/-- **First Betti number one: the reading of a closed piece.** -/
theorem exists_stretchedCounts_reading
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hrule : HasClosedSignRule sgn) {P : (Comparison.ofDegree fillSign glueSign).Piece}
    (hP : P.manifold.numEnds = 0) {Φ : P.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}
    (hΦ : P.manifold.orientation.Preserves o Φ) (hb : bettiNumber 1 M = 1)
    {c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (β : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ)
    (hβ : β (QuotientAddGroup.mk c₀) = 1) :
    ∃ (m₀ : P.manifold.H) (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ),
      m₀ + m₀ = P.base.1 ∧ (∀ S, HasStretchedCount o S c₀ (SW S)) ∧
      (∀ S, ∃ c, IsHalfChernClass o S c) ∧
      (∀ c, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S c}.Finite) ∧
      ∀ d : P.manifold.Data P.manifold.basisH,
        d.periods = intClass P.manifold.basisH
          (β.comp (P.manifold.homologyEquiv Φ.toHomeomorph).toAddMonoidHom) →
        (∃ ν : ℤˣ, ∀ h, mapSeries (d.relClass P.base.1) (sgn _ d) h = ν *
          ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S
            (P.manifold.homologyEquiv Φ.toHomeomorph h +
              P.manifold.homologyEquiv Φ.toHomeomorph m₀)), SW S) ∧
        ∀ S c, IsHalfChernClass o S c → SW S ≠ 0 → ∃ z,
          P.manifold.homologyEquiv Φ.toHomeomorph (d.relClass P.base.1 z) +
            P.manifold.homologyEquiv Φ.toHomeomorph m₀ = c := by
  have := P.manifold.compactSpace_of_numEnds_eq_zero hP
  have hconn := P.base.2.1
  obtain ⟨t, rfl⟩ := (singularHomologyCongr ℤ Φ.toHomeomorph 1).surjective c₀
  set α := β.comp (P.manifold.homologyEquiv Φ.toHomeomorph).toAddMonoidHom with hα
  have hαt : α (P.manifold.classMap t) = 1 := hβ
  have hpos : ∀ {d : P.manifold.Data P.manifold.basisH},
      d.periods = intClass P.manifold.basisH α →
      0 < P.manifold.basisH.constr ℤ d.periods (P.manifold.classMap t) := fun h => by
    rw [h, constr_intClass, hαt]
    norm_num
  obtain ⟨d₀, hd₀⟩ := hex P.manifold hconn (intClass P.manifold.basisH α) fun i => by
    match i with
    | none => exact ⟨P.manifold.classMap t, mem_univ _, by rw [constr_intClass, hαt]; norm_num⟩
    | some i => exact (Fin.cast hP i).elim0
  obtain ⟨m₀, hm₀⟩ := IsCentre.exists_add_self_eq P.base.2.2 hP d₀ hΦ
  have hcls : ∀ S, ∃ c, IsHalfChernClass o S c :=
    d₀.exists_isHalfChernClass_of_isCentre hP hΦ P.base.2.2
  choose c hc using hcls
  choose SW hSW using fun S =>
    d₀.exists_hasStretchedCount hP hΦ P.base.2.2 hm₀ hb (hpos hd₀) (hc S)
  have hfib := fun c => finite_setOf_isHalfChernClass o c
  refine ⟨m₀, SW, hm₀, hSW, fun S => ⟨c S, hc S⟩, hfib, fun d hd => ?_⟩
  obtain ⟨ε, hε⟩ := hrule P.manifold hP
  have h := d.finsum_relClass_eq_of_hasStretchedCount hP hΦ P.base.2.2 hm₀
    (fun S => ⟨c S, hc S⟩) hfib hb (hpos hd) hSW (sgn := sgn _ d) (hε d)
  exact ⟨⟨ε, h.1⟩, h.2⟩

/-- **Infinite cyclic homology: each level of a closed piece is one count**, up to one sign. -/
theorem exists_sign_hasStretchedCount_level
    (hex : ∀ (P : TorusManifold), ConnectedSpace P.carrier →
      ∀ x : Fin (finrank ℤ P.H) → ℝ,
        (∀ i, ∃ g ∈ testClasses P i, P.basisH.constr ℤ x g ≠ 0) →
          ∃ d : P.Data P.basisH, d.periods = x)
    (hrule : HasClosedSignRule sgn) {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0) {P : (Comparison.ofDegree fillSign glueSign).Piece}
    (hP : P.manifold.numEnds = 0) {Φ : P.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}
    (hΦ : P.manifold.orientation.Preserves o Φ) (c : P.manifold.H →+ ℤ)
    (hc : c ((P.manifold.homologyEquiv Φ.toHomeomorph).symm (QuotientAddGroup.mk t)) = 1)
    (d : P.manifold.Data P.manifold.basisH) (hd : d.periods = intClass P.manifold.basisH c) :
    ∃ ν : ℤˣ, ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t ((ν : ℤ) * ∑ᶠ z : {z : d.Zero //
        2 * c (d.relClass P.base.1 z) + c P.base.1 = 2 * j}, sgn _ d z.1) := by
  have := P.manifold.compactSpace_of_numEnds_eq_zero hP
  have hconn := P.base.2.1
  obtain ⟨hb, -⟩ := Chambers.bettiNumber_one_of_generator ht ht'
  set e := P.manifold.homologyEquiv Φ.toHomeomorph with he
  have hβe : (c.comp e.symm.toAddMonoidHom).comp e.toAddMonoidHom = c :=
    AddMonoidHom.ext fun x => congrArg c (e.symm_apply_apply x)
  obtain ⟨m₀, SW, hm₀, hSW, -, -, hread⟩ :=
    exists_stretchedCounts_reading (o := o) hex hrule hP hΦ hb (c.comp e.symm.toAddMonoidHom) hc
  obtain ⟨⟨ν, hν⟩, -⟩ := hread d (hd.trans (congrArg _ hβe.symm))
  refine ⟨ν, fun j S hS => ?_⟩
  set h := e.symm (QuotientAddGroup.mk (j • t)) - m₀ with hh
  have hev : e h + e m₀ = QuotientAddGroup.mk (j • t) := by
    rw [← map_add, hh, sub_add_cancel, AddEquiv.apply_symm_apply]
  have hlevel : ∀ x, 2 * c x + c P.base.1 = 2 * j ↔ x = h := by
    have hmk : ∀ i : ℤ, c (e.symm (QuotientAddGroup.mk (i • t))) = i := fun i => by
      rw [QuotientAddGroup.mk_zsmul, map_zsmul, map_zsmul, hc, smul_eq_mul, mul_one]
    intro x
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (e (x + m₀))
    obtain ⟨i, rfl⟩ := ht y
    have hx : x + m₀ = e.symm (QuotientAddGroup.mk (i • t)) := by
      rw [hy, AddEquiv.symm_apply_apply]
    have hxi : c x + c m₀ = i := by rw [← map_add, hx, hmk]
    rw [← hm₀, map_add]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · obtain rfl : i = j := by omega
      rw [hh, ← hx, add_sub_cancel_right]
    · rw [h2, hh, map_sub, hmk]
      omega
  have hS' : {S' | IsHalfChernClass o S' (e h + e m₀)} = {S} := by
    rw [hev]
    refine Subsingleton.eq_singleton_of_mem (subsingleton_setOf_isHalfChernClass o _
      fun g hg => ?_) hS
    obtain ⟨i, rfl⟩ := ht g
    obtain ⟨r, hr, hr'⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 hg
    rw [smul_smul] at hr'
    rw [(mul_eq_zero.1 (ht' _ hr')).resolve_left hr, zero_smul]
  have hsum : ∑ᶠ z : {z : d.Zero // 2 * c (d.relClass P.base.1 z) + c P.base.1 = 2 * j},
      sgn _ d z.1 = (ν : ℤ) * SW S := by
    rw [finsum_subtype_eq_finsum_cond
      (fun z => 2 * c (d.relClass P.base.1 z) + c P.base.1 = 2 * j)]
    refine Eq.trans (finsum_congr fun z => finsum_congr_Prop (propext (hlevel _)) fun _ => rfl)
      ((hν h).trans ?_)
    show (ν : ℤ) * ∑ᶠ T ∈ {S' | IsHalfChernClass o S' (e h + e m₀)}, SW T = _
    rw [hS', finsum_mem_singleton]
  rw [hsum, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  exact hSW S

end SeibergWitten.MengTaubes

end
