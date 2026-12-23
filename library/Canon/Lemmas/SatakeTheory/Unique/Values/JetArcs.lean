import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPowers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetWindows
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.CompletePoints
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel

/-!
# Arcs with given jets

The jets of a smooth group lift to arcs naturally in the algebra, and the action of a jet on the
lattice ambient is that of the arc.

## Main definitions

* `SatakeTheory.OneLabel.jetArc`: an arc with a given jet.

## Main results

* `SatakeTheory.OneLabel.exists_ofSeries_comp_eq`: truncated points of smooth algebras lift.
* `SatakeTheory.OneLabel.familyPoint_ambientAction`: the action of jets on points.
* `SatakeTheory.OneLabel.exists_classWindow_eq_act`: the action of arcs on the points of classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement Opposite
open scoped PowerSeries

namespace SatakeTheory.OneLabel

/-- **Points of a smooth algebra in truncated polynomials lift** to power series. -/
theorem exists_ofSeries_comp_eq {k B R : Type u} [CommRing k] [CommRing B] [Algebra k B]
    [Algebra.FormallySmooth k B] [CommRing R] [Algebra k R] {m : ℕ} (hm : m ≠ 0)
    (ψ : B →ₐ[k] TruncatedDisc R m) :
    ∃ φ : B →ₐ[k] R⟦X⟧, (TruncatedDisc.ofSeries.restrictScalars k).comp φ = ψ := by
  let p : R⟦X⟧ →ₐ[k] TruncatedDisc R m := TruncatedDisc.ofSeries.restrictScalars k
  have hp : Function.Surjective p := TruncatedDisc.ofSeries_surjective
  have hker (f : R⟦X⟧) : f ∈ RingHom.ker p ↔ ∀ n < m, PowerSeries.coeff n f = 0 := by
    refine ⟨fun h n hn => ?_, fun h => TruncatedDisc.ext_coeff fun n hn => ?_⟩
    · rw [← TruncatedDisc.coeff_ofSeries hn, show TruncatedDisc.ofSeries f = 0 from h, map_zero]
    · rw [map_zero]
      exact (TruncatedDisc.coeff_ofSeries hn f).trans (h n hn)
  have : IsAdicComplete (RingHom.ker p) R⟦X⟧ := by
    refine isAdicComplete_of_le (I := Ideal.span {PowerSeries.X}) (fun f hf => ?_) (c := m) ?_
    · exact Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2
        ((PowerSeries.coeff_zero_eq_constantCoeff_apply f).symm.trans
          ((hker f).1 hf 0 (Nat.pos_of_ne_zero hm))))
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, hker]
      exact PowerSeries.X_pow_dvd_iff.1 dvd_rfl
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    ((Ideal.quotientKerAlgEquivOfSurjective hp).symm.toAlgHom.comp ψ)
  exact ⟨φ, AlgHom.ext fun b => (Ideal.quotientKerAlgEquivOfSurjective hp).symm.injective
    ((Ideal.quotientKerAlgEquivOfSurjective_symm_apply hp (φ b)).trans (AlgHom.congr_fun hφ b))⟩

section Arc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]

variable (k H) in
/-- The universal jet lifts to an arc. -/
theorem exists_coeff_eq_coordinate (m : ℕ) : ∃ υ : ArcGroup k H (JetAlgebra k H m),
    ∀ a, ∀ n < m, PowerSeries.coeff n (υ.val.ofConv a) = JetAlgebra.coordinate a n := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨1, fun _ n hn => absurd hn n.not_lt_zero⟩
  obtain ⟨φ, hφ⟩ := exists_ofSeries_comp_eq hm (universalJet k H m)
  refine ⟨Points.ofAlgHom k H φ, fun a n hn => ?_⟩
  rw [← coeff_universalJet hn, ← hφ]
  exact (TruncatedDisc.coeff_ofSeries hn _).symm

variable {m : ℕ} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  (φ : JetAlgebra k H m →ₐ[k] R)

/-- An arc with a given jet. -/
def jetArc : ArcGroup k H R :=
  pointsMap k H (PowerSeries.mapAlgHom φ) (exists_coeff_eq_coordinate k H m).choose

theorem coeff_jetArc (a : H) {n : ℕ} (hn : n < m) :
    PowerSeries.coeff n ((jetArc φ).val.ofConv a) = φ (JetAlgebra.coordinate a n) := by
  rw [← (exists_coeff_eq_coordinate k H m).choose_spec a n hn]
  exact PowerSeries.coeff_map _ _ _

/-- The arcs are natural in the algebra. -/
theorem map_jetArc (f : R →ₐ[k] S) :
    pointsMap k H (PowerSeries.mapAlgHom f) (jetArc φ) = jetArc (f.comp φ) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => PowerSeries.ext fun _ => rfl))

end Arc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]
  (ρ : MatrixRealisation k H) {N : ℕ} {R : CommAlgCat.{u} k} (φ : JetAlgebra k H (2 * N) →ₐ[k] R)

omit [Algebra.FormallySmooth k H] in
/-- Jets of arcs in the given coordinate do not rescale. -/
theorem factor_jet_id {m : ℕ} (a : ArcGroup k H R) : ((DiscChange.id R).jet m a).factor = 1 :=
  (congrArg (Units.map _) DiscChange.factor_id).trans (map_one _)

/-- The matrix of a jet is that of its arc. -/
theorem discJetMatrix_jetArc (j : Fin ρ.count) :
    ρ.discJetMatrix N j ((DiscChange.id R).jet (2 * N) (jetArc φ)) = (ρ.jetMatrix j N).map φ := by
  ext p q
  have h : ρ.discJetEntry N j ((DiscChange.id R).jet (2 * N) (jetArc φ)) p.down.2 q.down.1
      p.down.1 = TruncatedDisc.ofSeries (PowerSeries.X ^ p.down.2.1 *
        (jetArc φ).val.ofConv (ρ.coeff j q.down.1 p.down.1)) := by
    rw [MatrixRealisation.discJetEntry, factor_jet_id, one_zpow, Units.val_one, mul_one, mul_one,
      map_mul, map_pow, TruncatedDisc.ofSeries_X]
    rfl
  refine (congrArg (TruncatedDisc.coeff _) h).trans
    ((TruncatedDisc.coeff_ofSeries q.down.2.2 _).trans ?_)
  rw [PowerSeries.coeff_X_pow_mul', Matrix.map_apply, MatrixRealisation.jetMatrix, Matrix.of_apply,
    apply_ite φ, map_zero]
  refine if_congr Iff.rfl (coeff_jetArc φ _ ?_) rfl
  omega

omit [Algebra.FormallySmooth k H] in
/-- A family of matrices acts on a point as its value there. -/
theorem familyPoint_familyAction {K : CommAlgCat.{u} k}
    (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k) (φ : K →ₐ[k] R)
    {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K} (hC : ∀ j, ∃ D, C j * D = 1)
    (hC' : ∀ j, ∃ D, (C j).map φ * D = 1) :
    familyPoint ρ N x φ ≫ ρ.familyAction N C hC = ρ.movedPoint N x (fun j => (C j).map φ) hC' := by
  refine (ρ.comp_familyAction φ (familyPoint ρ N x φ) (familyPoint_hom ρ x φ) hC hC').trans ?_
  rw [familyPoint_projection]

/-- **The action of jets on points** is that of their arcs. -/
theorem familyPoint_ambientAction (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k) :
    familyPoint ρ N (K := .of k (JetAlgebra k H (2 * N))) x φ ≫ ρ.ambientAction N =
      (ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) (jetArc φ)) x := by
  have hC (j) : ∃ D, (ρ.jetMatrix j N).map φ * D = 1 :=
    ⟨_, discJetMatrix_jetArc ρ φ j ▸ ρ.discJetMatrix_mul_inv N j _⟩
  refine (familyPoint_familyAction ρ (K := .of k (JetAlgebra k H (2 * N))) x φ
    (fun j => ρ.jetMatrix_rightInverse j N) hC).trans ?_
  exact ρ.movedPoint_congr N (fun j => (discJetMatrix_jetArc ρ φ j).symm) _ _

section Products

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {m : ℕ} {R S : CommAlgCat.{u} k}

/-- Jets of arcs are natural in the algebra. -/
theorem map_jet_id (f : R ⟶ S) (a : ArcGroup k H R) :
    DiscJet.map f.hom ((DiscChange.id R).jet m a) =
      (DiscChange.id S).jet m (pointsMap k H (PowerSeries.mapAlgHom f.hom) a) := by
  refine DiscJet.ext ?_ (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_)))
  · exact (congrArg (Units.map _) (factor_jet_id a)).trans
      ((map_one _).trans (factor_jet_id _).symm)
  · exact TruncatedDisc.map_ofSeries _ _

/-- Jets of products of arcs are products. -/
theorem jet_id_mul (a b : ArcGroup k H R) : (DiscChange.id R).jet m (a * b) =
    (DiscChange.id R).jet m a * (DiscChange.id R).jet m b := by
  have h := (DiscChange.id R).jet_comp (DiscChange.id R) (m := m) b a
  exact h.trans (congrArg (_ * ·) (DiscJet.map_id _))

variable {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Arcs move the points of loops** to those of their products. -/
theorem act_jet_loopPointOver {g : LoopGroup k H R} (hg : HasLevel ρ N g) (a : ArcGroup k H R) :
    (ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) (loopPointOver hg) =
      loopPointOver (hg.mul_loops_mul (DiscChange.id R) a 1) := by
  refine Eq.trans (congrArg _ ?_) (discJetPoints_act_loopPointOver (DiscChange.id R) a hg 1)
  exact ((congrArg (· ≫ loopPointOver hg) ((algSpec (.of k)).map_id (op R))).trans
    (Category.id_comp _)).symm

variable [Algebra.FinitePresentation k H]

/-- **Arcs move the points of classes** to those of their products. -/
theorem exists_classWindow_eq_act {g : LoopGroup k H R}
    {c c' : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c)
    (hg : c = loopTorsorClass k H R g) (a : ArcGroup k H R)
    (hg' : c' = loopTorsorClass k H R (ArcGroup.toLoopGroup k H R a * g)) :
    ∃ hc' : IsLoopClass ρ N c', classWindow hc' =
      (ρ.discJetPoints N).act R ((DiscChange.id R).jet (2 * N) a) (classWindow hc) := by
  subst hg hg'
  have h := OpenWindow.isLoopClass_loopTorsorClass.1 hc
  have h' := h.mul_loops_mul (DiscChange.id R) a 1
  have e : ArcGroup.toLoopGroup k H R a * (DiscChange.id R).loops H g *
      ArcGroup.toLoopGroup k H R 1 = ArcGroup.toLoopGroup k H R a * g := by
    rw [map_one, mul_one, DiscChange.loops_id]
  refine ⟨⟨_, h', congrArg _ e⟩, ?_⟩
  have h₁ : classWindow hc = loopPointOver h := Over.OverMorphism.ext (classWindow_left hc h rfl)
  rw [h₁]
  exact (Over.OverMorphism.ext (classWindow_left _ h' (congrArg _ e))).trans
    (act_jet_loopPointOver h a).symm

end Products

end SatakeTheory.OneLabel

end
