/-
Implementers that are natural in isomorphisms of finite nets.
-/
import Canon.Lemmas.ConformalNet.FiniteSummands
import Canon.Lemmas.Supplements.ConformalNets.NetCharacters

/-!
# Natural implementers

A diffeomorphism supported inside an interval is implemented in each finite net by a unitary
element, unique up to the centre. Automorphisms of the net fix the implementers on each minimal
central projection that they fix. So implementers can be chosen once for all finite nets such that
isomorphisms of nets carry them to each other.

## Main results

* `Supplements.ConformalNets.exists_minimalCentral`: a finite net has minimal central projections.
* `Supplements.ConformalNets.exists_natural_implementer`: natural implementers.
-/

open Set VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace Supplements.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A : Net} {K : Interval}

/-- The unit of a finite net is a sum of minimal central projections, up to zeros. -/
theorem exists_minimalCentral (hA : A.IsFinite) (K : Interval) :
    ∃ (n : ℕ) (e : Fin n → (A.alg K).Elements), (∀ i, e i = 0 ∨ IsMinimalCentral A K (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = 1 := by
  obtain ⟨n, P, hirr, horth, hsum⟩ := hA.exists_centralFamily
  refine ⟨n, fun i => (P i).proj K, fun i => or_iff_not_imp_left.2 fun h₀ =>
    ⟨(P i).commute K, (P i).isStarProjection K, h₀, fun z hz => ?_⟩,
    fun i j hij => horth i j hij K, hsum K⟩
  obtain ⟨c, hc⟩ := ((hirr i).2 K).inter_commutant.subset ⟨((P i).projection K z).2,
    mem_commutant_iff.2 fun g hg => by
      obtain ⟨y, hy⟩ := (P i).projection_surjective K ⟨g, hg⟩
      have h := congrArg (fun x => ((P i).projection K x).1) (hz y).eq
      simp only [map_mul, hy] at h
      exact h.symm⟩
  have h : (P i).projection K z = c • 1 :=
    Subtype.ext (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))
  refine ⟨c, ?_⟩
  rw [← (P i).extend_projection, h, map_smul, ← map_one ((P i).projection K),
    (P i).extend_projection, one_mul]

/-- Elements of a finite net with the same products with minimal central projections are equal. -/
theorem eq_of_forall_minimalCentral (hA : A.IsFinite) {x y : (A.alg K).Elements}
    (h : ∀ e, IsMinimalCentral A K e → x * e = y * e) : x = y := by
  obtain ⟨n, e, he, -, hsum⟩ := exists_minimalCentral hA K
  rw [← mul_one x, ← mul_one y, ← hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h₀ | hi
  · rw [h₀, mul_zero, mul_zero]
  · exact h _ hi

/-- An element of a finite net can be prescribed on the minimal central projections. -/
theorem exists_forall_minimalCentral (hA : A.IsFinite) (b : (A.alg K).Elements → (A.alg K).Elements)
    (hb : ∀ e, IsMinimalCentral A K e → b e * e = b e) :
    ∃ x : (A.alg K).Elements, ∀ e, IsMinimalCentral A K e → x * e = b e := by
  classical
  obtain ⟨n, e, he, horth, hsum⟩ := exists_minimalCentral hA K
  have key : ∀ {p x : (A.alg K).Elements} {c : ℂ}, IsStarProjection p → x = c • p → x * x = x →
      x ≠ 0 → x = p := fun {p x c} hp hx hxx hx₀ => by
    have h : (c * c) • p = c • p := by
      rw [← smul_smul, ← hx]
      nth_rewrite 2 [← hxx]
      rw [hx, smul_mul_smul_comm, hp.isIdempotentElem.eq, smul_smul]
    have hp₀ : p ≠ 0 := fun h => hx₀ (by rw [hx, h, smul_zero])
    have hc₀ : c ≠ 0 := fun h => hx₀ (by rw [hx, h, zero_smul])
    rw [hx, mul_right_cancel₀ hc₀ ((smul_left_injective ℂ hp₀ h).trans (one_mul c).symm), one_smul]
  -- each minimal central projection is among them
  have hmem : ∀ f, IsMinimalCentral A K f → ∃ j, f = e j := fun f hf => by
    obtain ⟨j, hj⟩ : ∃ j, f * e j ≠ 0 := by
      by_contra! h
      exact hf.ne_zero (by
        rw [← mul_one f, ← hsum, Finset.mul_sum, Finset.sum_eq_zero fun i _ => h i])
    have hej : IsMinimalCentral A K (e j) :=
      (he j).resolve_left fun h => hj (by rw [h, mul_zero])
    obtain ⟨c, hc⟩ := hf.exists_mul_eq _ hej.commute
    obtain ⟨d, hd⟩ := hej.exists_mul_eq _ hf.commute
    have hidem : f * e j * (f * e j) = f * e j := by
      rw [mul_assoc, ← mul_assoc (e j), (hej.commute f).eq, mul_assoc f,
        hej.isStarProjection.isIdempotentElem.eq, ← mul_assoc, hf.isStarProjection.isIdempotentElem.eq]
    exact ⟨j, (key hf.isStarProjection ((hf.commute _).eq.trans hc) hidem hj).symm.trans
      (key hej.isStarProjection hd hidem hj)⟩
  refine ⟨∑ i, if IsMinimalCentral A K (e i) then b (e i) else 0, fun f hf => ?_⟩
  obtain ⟨j, rfl⟩ := hmem f hf
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · rw [if_pos hf, hb _ hf]
  · intro i _ hij
    split_ifs with hi
    · rw [← hb _ hi, mul_assoc, horth i j hij, mul_zero]
    · exact zero_mul _
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Isomorphisms of nets carry minimal central projections to such. -/
theorem IsMinimalCentral.map {B : Net} (α : NetIso A B) {e : (A.alg K).Elements}
    (he : IsMinimalCentral A K e) : IsMinimalCentral B K (α.hom K e) := by
  have hα : ∀ x y, α.hom K (x * y) = α.hom K x * α.hom K y := map_mul (α.hom K).toStarAlgHom
  refine ⟨fun x => ?_, he.isStarProjection.map (α.hom K).toStarAlgHom, fun h => he.ne_zero
    ((α.bijective K).1 (h.trans (map_zero (α.hom K).toStarAlgHom).symm)), fun z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := (α.bijective K).2 x
    exact (hα _ _).symm.trans ((congrArg (α.hom K) (he.commute x).eq).trans (hα _ _))
  · obtain ⟨z, rfl⟩ := (α.bijective K).2 z
    obtain ⟨c, hc⟩ := he.exists_mul_eq z fun x => (α.bijective K).1
      ((hα _ _).trans ((hz _).eq.trans (hα _ _).symm))
    exact ⟨c, (hα _ _).symm.trans ((congrArg (α.hom K) hc).trans
      (map_smul (α.hom K).toStarAlgHom c e))⟩

/-- **Natural implementers.** A supported diffeomorphism has implementers in all finite nets that
isomorphisms of nets carry to each other. -/
theorem exists_natural_implementer (hK : K.hi - K.lo < 4) {a b : ℝ} {w : ℝ → ℝ} (ha : K.lo < a)
    (hb : b < K.hi) (hw : IsSupportedDiffeo a b w) {g : Interval.Emb K K}
    (hg : ∀ t, (g t : ℝ) = w t) :
    ∃ x : ∀ A : FiniteNet, (A.net.alg K).Elements, (∀ A, IsImplementer A.net g (x A)) ∧
      ∀ {A B : FiniteNet} (α : NetIso A.net B.net), α.hom K (x A) = x B := by
  classical
  obtain ⟨g', hg', hr, hfix⟩ := exists_supportedEmb hw ha hb
  obtain rfl : g' = g := Interval.Emb.ext (funext fun t => Subtype.ext ((hg' t).trans (hg t).symm))
  choose y hy using fun A : FiniteNet => A.isConformal.innerCovariance g' hr hfix
  let T := Σ A : FiniteNet, {e : (A.net.alg K).Elements // IsMinimalCentral A.net K e}
  let s : Setoid T :=
    { r := fun p q => ∃ α : NetIso p.1.net q.1.net, α.hom K p.2.1 = q.2.1
      iseqv := ⟨fun p => ⟨NetIso.id _, rfl⟩, fun {p q} ⟨α, hα⟩ => by
          obtain ⟨β, hβ, -⟩ := α.exists_inverse
          refine ⟨β, ?_⟩
          rw [← hα]
          exact congrArg (fun γ : NetIso p.1.net p.1.net => γ.hom K p.2.1) hβ,
        fun {p q r} ⟨α, hα⟩ ⟨β, hβ⟩ => ⟨α.comp β, (congrArg (β.hom K) hα).trans hβ⟩⟩ }
  have hbase : ∀ p : T, ∃ (z : (p.1.net.alg K).Elements) (r : T), r = (Quotient.mk s p).out ∧
      ∃ α : NetIso r.1.net p.1.net, α.hom K r.2.1 = p.2.1 ∧
        z = α.hom K (y r.1 * r.2.1) := fun p => by
    obtain ⟨α, hα⟩ := Quotient.mk_out (s := s) p
    exact ⟨_, _, rfl, α, hα, rfl⟩
  choose z hz using hbase
  have hnat : ∀ (p q : T) (β : NetIso p.1.net q.1.net), β.hom K p.2.1 = q.2.1 →
      β.hom K (z p) = z q := fun p q β hβ => by
    obtain ⟨r, hr₁, α, hα, hzp⟩ := hz p
    obtain ⟨r', hr₂, α', hα', hzq⟩ := hz q
    obtain rfl : r = r' := hr₁.trans ((congrArg Quotient.out
      (Quotient.sound (s := s) ⟨β, hβ⟩)).trans hr₂.symm)
    obtain ⟨δ, hδ, hδ'⟩ := α'.exists_inverse
    have h₁ : ∀ x, δ.hom K (α'.hom K x) = x := fun x =>
      congrArg (fun γ : NetIso r.1.net r.1.net => γ.hom K x) hδ
    have h₂ : ∀ x, α'.hom K (δ.hom K x) = x := fun x =>
      congrArg (fun γ : NetIso q.1.net q.1.net => γ.hom K x) hδ'
    let γ : NetIso r.1.net r.1.net := (α.comp β).comp δ
    have hγ : γ.hom K r.2.1 = r.2.1 := by
      show δ.hom K (β.hom K (α.hom K r.2.1)) = r.2.1
      rw [hα, hβ, ← hα', h₁]
    have h := hom_implementer_mul r.1.isConformal hK γ r.2.2 hγ ha hb hw hg (hy r.1)
    have h' : γ.hom K (y r.1 * r.2.1) = y r.1 * r.2.1 :=
      ((map_mul (γ.hom K).toStarAlgHom _ _).trans (congrArg (γ.hom K (y r.1) * ·) hγ)).trans h
    rw [hzp, hzq]
    exact (h₂ _).symm.trans (congrArg (α'.hom K) h')
  -- an element with the chosen values on the minimal central projections
  have hval : ∀ A : FiniteNet, ∃ x : (A.net.alg K).Elements, ∀ e (he : IsMinimalCentral A.net K e),
      x * e = z ⟨A, e, he⟩ := fun A => by
    obtain ⟨x, hx⟩ := exists_forall_minimalCentral A.isFinite
      (fun e => if he : IsMinimalCentral A.net K e then z ⟨A, e, he⟩ else 0) fun e he => by
        rw [dif_pos he]
        obtain ⟨r, -, α, hα, hzp⟩ := hz ⟨A, e, he⟩
        rw [hzp]
        refine (congrArg (α.hom K (y r.1 * r.2.1) * ·) hα.symm).trans
          ((map_mul (α.hom K).toStarAlgHom _ _).symm.trans (congrArg (α.hom K) ?_))
        rw [mul_assoc, r.2.2.isStarProjection.isIdempotentElem.eq]
    exact ⟨x, fun e he => (hx e he).trans (dif_pos he)⟩
  choose x hx using hval
  refine ⟨x, fun A => ?_, fun {A B} α => eq_of_forall_minimalCentral B.isFinite fun f hf => ?_⟩
  · have hxe : ∀ e, IsMinimalCentral A.net K e → ∃ u, IsImplementer A.net g' u ∧ x A * e = u * e ∧
        star (x A) * e = star u * e := fun e he => by
      obtain ⟨r, -, α, hα, hzp⟩ := hz ⟨A, e, he⟩
      have h : x A * e = α.hom K (y r.1) * e := (hx A e he).trans (hzp.trans
        ((map_mul (α.hom K).toStarAlgHom _ _).trans (congrArg (α.hom K (y r.1) * ·) hα)))
      refine ⟨_, IsImplementer.map (α.bijective K).2 (α.natural _) (hy r.1), h, ?_⟩
      have h' := congrArg star h
      rwa [star_mul, star_mul, he.isStarProjection.isSelfAdjoint.star_eq, (he.commute _).eq,
        (he.commute _).eq] at h'
    refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, fun v => ?_⟩ <;>
      refine eq_of_forall_minimalCentral A.isFinite fun e he => ?_ <;>
      obtain ⟨u, hu, h₁, h₂⟩ := hxe e he
    · rw [mul_assoc, h₁, ← (he.commute u).eq, ← mul_assoc, h₂, mul_assoc, (he.commute u).eq,
        ← mul_assoc, Unitary.star_mul_self_of_mem hu.1]
    · rw [mul_assoc, h₂, ← (he.commute (star u)).eq, ← mul_assoc, h₁, mul_assoc,
        (he.commute (star u)).eq, ← mul_assoc, Unitary.mul_star_self_of_mem hu.1]
    · rw [hu.2, mul_assoc _ (star (x A)), h₂, ← (he.commute (star u)).eq, mul_assoc (x A),
        ← mul_assoc v, ← (he.commute v).eq, ← mul_assoc (x A), ← mul_assoc (x A), h₁,
        mul_assoc u e v, (he.commute v).eq, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
        (he.commute (star u)).eq]
  · obtain ⟨β, hβ, hβ'⟩ := α.exists_inverse
    have hαβ : α.hom K (β.hom K f) = f := congrArg (fun γ : NetIso B.net B.net => γ.hom K f) hβ'
    have he := hf.map β
    have h : α.hom K (x A * β.hom K f) = α.hom K (x A) * f :=
      (map_mul (α.hom K).toStarAlgHom _ _).trans (congrArg (α.hom K (x A) * ·) hαβ)
    rw [hx A _ he] at h
    exact h.symm.trans ((hnat ⟨A, _, he⟩ ⟨B, f, hf⟩ α hαβ).trans (hx B f hf).symm)

end Supplements.ConformalNets

end
