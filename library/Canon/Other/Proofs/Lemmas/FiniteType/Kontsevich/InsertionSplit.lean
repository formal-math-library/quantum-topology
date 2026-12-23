import Canon.Other.Proofs.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LevelSplit
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.HeightChange
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnframedSeries
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Rates that split along a band of levels

Two families of curves agree in height outside a window on one component, the window fills a band
of levels, and the rates of chords are those of the second family outside the band and vanish in
the band unless both ends lie in the window. Then the integral of the first family is the
connected sum, at that component, of the integral of the second and of the window.
-/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The signs of the descending ends of a chord times its rate: its factor in the weight of a
pairing. -/
def signedRate (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (c : (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  downSign γ c.1 * downSign γ c.2 * chordRate γ c

/-- The integrand with arbitrary factors for the chords. -/
def weightedIntegrand (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ) (m : ℕ) (t : Fin m → ℝ) :
    ChordSpace ℂ (Skeleton.circles n) m :=
  ∑ᶠ P ∈ pairings γ t, (∏ j, r (P j)) • ChordSpace.ofDiagram ℂ (pairingDiagram P)

/-- The pairings with both ends of every chord on the component `i` in `[a, b]`. -/
def windowPairings (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (a b : ℝ)
    (t : Fin m → ℝ) : Set (Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :=
  {P | P ∈ pairings γ t ∧ ∀ j c, (endpoints P (j, c)).1 = i ∧ (endpoints P (j, c)).2 ∈ Icc a b}

/-- The integrand of a window, on the circle. -/
def windowIntegrand (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ) (i : Fin n) (a b : ℝ) (m : ℕ) (t : Fin m → ℝ) :
    ChordSpace ℂ Skeleton.circle m :=
  ∑ᶠ P ∈ windowPairings γ i a b t, (∏ j, r (P j)) •
    ChordSpace.ofDiagram ℂ (pairingDiagram (onCircle ∘ P))

/-- At a level that is no critical value a smooth closed family has finitely many chords. -/
lemma finite_chordsAt (hs : ∀ i, ContDiff ℝ ∞ (γ i)) {t : ℝ} (ht : t ∈ levels γ) :
    (chordsAt γ t).Finite := by
  have hA : ∀ c, {s ∈ Icc (0 : ℝ) 1 | height (γ c s) = t}.Finite := fun c => by
    have hh : ContDiff ℝ ∞ (height ∘ γ c) := contDiff_euclidean.1 (hs c) 2
    refine (isCompact_Icc.inter_right (isClosed_eq hh.continuous continuous_const)).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [((hh.differentiable (by simp) x).hasDerivAt.eventually_ne (c := t)
      (ht.2 (c, x) hx.2))] with y hy hy'
    exact hy hy'.2
  have hU : (⋃ c, Prod.mk c '' {s ∈ Icc (0 : ℝ) 1 | height (γ c s) = t}).Finite :=
    finite_iUnion fun c => (hA c).image _
  refine (hU.prod hU).subset fun c ⟨h1, h2, e1, e2, _⟩ => ?_
  exact ⟨mem_iUnion.2 ⟨c.1.1, c.1.2, ⟨Ico_subset_Icc_self h1, e1⟩, rfl⟩,
    mem_iUnion.2 ⟨c.2.1, c.2.2, ⟨Ico_subset_Icc_self h2, e2⟩, rfl⟩⟩

/-- A functional of a sum over finitely many pairings, pairing by pairing. -/
lemma finite_pairings (hs : ∀ i, ContDiff ℝ ∞ (γ i)) {t : Fin m → ℝ}
    (ht : ∀ j, t j ∈ levels γ) : (pairings γ t).Finite :=
  (Finite.pi' fun j => finite_chordsAt hs (ht j)).subset fun _ hP j => hP j

/-- The window `[a, b]` on the component `i` of `γ'` fills the band `[lo, hi]` of levels, and
outside it the height is that of `γ`. The rates `r` are those of `γ` outside the band, and inside
it they vanish on chords not in the window, as do those of `γ`. -/
structure IsBandInsertion (γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ) (i : Fin n) (a b lo hi : ℝ) : Prop where
  smooth : ∀ c, ContDiff ℝ ∞ (γ c)
  periodic : ∀ c, Periodic (γ c) 1
  smooth' : ∀ c, ContDiff ℝ ∞ (γ' c)
  periodic' : ∀ c, Periodic (γ' c) 1
  le : a ≤ b
  mem_Ioo : a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1
  levels_eq : ∀ t ∉ Icc lo hi, (t ∈ levels γ' ↔ t ∈ levels γ)
  chordsAt_eq : ∀ t ∉ Icc lo hi, chordsAt γ' t = chordsAt γ t
  window : ∀ s ∈ Icc a b, heightAt γ' (i, s) ∈ Icc lo hi
  window_end : ∀ s ∈ Icc a b, heightAt γ' (i, s) ∈ Ioo lo hi → s ∈ Ioo a b
  rate_out : ∀ t ∉ Icc lo hi, ∀ c ∈ chordsAt γ' t, r c = signedRate γ c
  rate_in : ∀ t ∈ Ioo lo hi, ∀ c ∈ chordsAt γ' t,
    ¬((c.1.1 = i ∧ c.1.2 ∈ Icc a b) ∧ c.2.1 = i ∧ c.2.2 ∈ Icc a b) → r c = 0
  vanish : ∀ t ∈ Ioo lo hi, ∀ c ∈ chordsAt γ t, signedRate γ c = 0

namespace IsBandInsertion

open LevelSplit

variable {r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ} {i : Fin n} {a b lo hi : ℝ}
  (h : IsBandInsertion γ γ' r i a b lo hi)
include h

/-- Where the integrand of the first family factors: outer levels outside the band and inner
levels in it, merged in any order. -/
theorem weightedIntegrand_merge {k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin (k + l))
    {o : Fin k → ℝ} {u : Fin l → ℝ} (ho : ∀ j, o j ∈ levels γ' \ Icc lo hi)
    (hu : ∀ j, u j ∈ levels γ' ∩ Ioo lo hi) (hinj : Injective (merge e (o, u))) :
    weightedIntegrand γ' r (k + l) (merge e (o, u)) =
      ChordSpace.connectSumAt (.inl i) rfl (integrand γ k o)
        (windowIntegrand γ' r i a b l u) := by
  classical
  set t := merge e (o, u)
  have hto : ∀ j, t (e (.inl j)) = o j := merge_inl e (o, u)
  have htu : ∀ j, t (e (.inr j)) = u j := merge_inr e (o, u)
  have hlev : ∀ q, t q ∈ levels γ' := fun q => by
    obtain ⟨j | j, rfl⟩ := e.surjective q
    · rw [hto]; exact (ho j).1
    · rw [htu]; exact (hu j).1
  have fP := finite_pairings h.smooth' hlev
  have hlo : ∀ j, o j ∈ levels γ := fun j => (h.levels_eq _ (ho j).2).1 (ho j).1
  have fo := finite_pairings h.smooth hlo
  have fw : (windowPairings γ' i a b u).Finite :=
    (finite_pairings h.smooth' fun j => (hu j).1).subset fun _ hP => hP.1
  rw [weightedIntegrand, finsum_mem_eq_finite_toFinset_sum _ fP, integrand,
    finsum_mem_eq_finite_toFinset_sum _ fo, windowIntegrand,
    finsum_mem_eq_finite_toFinset_sum _ fw]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm (s := fw.toFinset), ← Finset.sum_product']
  -- pairings with a chord in the band outside the window contribute nothing
  rw [← Finset.sum_filter_of_ne (p := fun P => (P ∘ e ∘ Sum.inr) ∈ windowPairings γ' i a b u)]
  swap
  · intro P hP hne
    rw [Finite.mem_toFinset] at hP
    refine ⟨fun j => (htu j).symm ▸ hP (e (.inr j)), fun j c => ?_⟩
    by_contra hc
    refine hne ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ (e (.inr j))), zero_smul]
    refine h.rate_in _ ((htu j).symm ▸ (hu j).2) _ (hP _) fun hh => hc ?_
    cases c
    · exact hh.1
    · exact hh.2
  refine Finset.sum_bij (fun P _ => (P ∘ e ∘ Sum.inl, P ∘ e ∘ Sum.inr)) (fun P hP => ?_)
    (fun P _ Q _ hPQ => ?_) (fun PQ hPQ => ?_) (fun P hP => ?_)
  · simp only [Finset.mem_filter, Finite.mem_toFinset] at hP
    refine Finset.mem_product.2 ⟨(Finite.mem_toFinset _).2 fun j => ?_,
      (Finite.mem_toFinset _).2 hP.2⟩
    rw [← h.chordsAt_eq _ (ho j).2, ← hto j]
    exact hP.1 _
  · simp only [Prod.mk.injEq] at hPQ
    funext q
    obtain ⟨j | j, rfl⟩ := e.surjective q
    · exact congrFun hPQ.1 j
    · exact congrFun hPQ.2 j
  · obtain ⟨Po, Pu⟩ := PQ
    simp only [Finset.mem_product, Finite.mem_toFinset] at hPQ
    refine ⟨Sum.elim Po Pu ∘ e.symm, ?_, Prod.ext (funext fun j => by simp)
        (funext fun j => by simp)⟩
    simp only [Finset.mem_filter, Finite.mem_toFinset]
    refine ⟨fun q => ?_, ?_⟩
    · obtain ⟨j | j, rfl⟩ := e.surjective q
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, hto,
          h.chordsAt_eq _ (ho j).2]
        exact hPQ.1 j
      · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, htu]
        exact hPQ.2.1 j
    · convert hPQ.2 using 1
      funext j; simp
  · simp only [Finset.mem_filter, Finite.mem_toFinset] at hP
    obtain ⟨hP, hPu, hwin⟩ := hP
    have hprod : ∏ q, r (P q) = pairingWeight γ (P ∘ e ∘ Sum.inl) * ∏ j, r (P (e (.inr j))) := by
      rw [← e.prod_comp, Fintype.prod_sum_type, pairingWeight]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      exact h.rate_out _ (ho j).2 _ (hto j ▸ hP _)
    have hend : ∀ j c, heightAt γ' (endpoints P (e (.inr j), c)) = u j := fun j c =>
      (heightAt_endpoints γ' hP _).trans (htu j)
    rw [ofDiagram_pairingDiagram_eq_connectSumAt e h.le (endpoints_injective γ' hinj hP)
      (fun j c => (hwin j c).1) (fun j c => ?_) (fun j c hi hmem => ?_), hprod]
    · simp only [map_smul, LinearMap.smul_apply, smul_smul, Function.comp_apply]
      rw [mul_comm]
    · refine h.window_end _ (hwin j c).2 ?_
      have h1 : (endpoints P (e (.inr j), c)).1 = i := (hwin j c).1
      have := hend j c
      rw [show endpoints P (e (.inr j), c) = (i, (endpoints P (e (.inr j), c)).2) from
        Prod.ext h1 rfl] at this
      exact this.symm ▸ (hu j).2
    · refine (ho j).2 ?_
      rw [← hto j, ← heightAt_endpoints γ' hP (e (.inl j), c),
        show endpoints P (e (.inl j), c) = (i, (endpoints P (e (.inl j), c)).2) from
          Prod.ext hi rfl]
      exact h.window _ hmem

/-- The integrand of the second family vanishes where some level is in the band. -/
lemma integrand_eq_zero {k : ℕ} {o : Fin k → ℝ} {j : Fin k} (hj : o j ∈ Ioo lo hi) :
    integrand γ k o = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun P hP => by
    rw [show pairingWeight γ P = ∏ q, signedRate γ (P q) from rfl,
      Finset.prod_eq_zero (Finset.mem_univ j) (h.vanish _ hj _ (hP j)), zero_smul]

/-- Splitting along a band: if the second family has the terms `Z` and the window the terms `X`,
then the weighted integrand of the first family is integrable and integrates to the connected sum
of the two. -/
theorem hasTerm_weighted {Z : ∀ k, ChordSpace ℂ (Skeleton.circles n) k}
    {X : ∀ l, ChordSpace ℂ Skeleton.circle l}
    (hZ : HasIntegral γ Z)
    (hX : ∀ l (ψ : ChordSpace ℂ Skeleton.circle l →ₗ[ℂ] ℂ),
      IntegrableOn (fun u => ψ (windowIntegrand γ' r i a b l u))
          (tuples (levels γ' ∩ Ioo lo hi) l) ∧
        ψ (X l) = prefactor l *
          ∫ u in tuples (levels γ' ∩ Ioo lo hi) l, ψ (windowIntegrand γ' r i a b l u))
    (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    IntegrableOn (fun t => φ (weightedIntegrand γ' r m t)) (simplex γ' m) ∧
      φ (UnframedCircleSeries.connectSumAt (.inl i) (UnframedCircleSeries.mk X) Z m) =
        prefactor m * ∫ t in simplex γ' m, φ (weightedIntegrand γ' r m t) := by
  classical
  set Lo := levels γ' \ Icc lo hi with hLodef
  set Li := levels γ' ∩ Ioo lo hi with hLidef
  have hlev' := measurableSet_levels h.smooth' h.periodic'
  have hLo : MeasurableSet Lo := hlev'.diff measurableSet_Icc
  have hLi : MeasurableSet Li := hlev'.inter measurableSet_Ioo
  have hsep : ∀ x ∈ Lo, (∀ y ∈ Li, y < x) ∨ ∀ y ∈ Li, x < y := fun x hx => by
    have hx2 := hx.2
    simp only [mem_Icc, not_and, not_le] at hx2
    rcases lt_or_ge x lo with h1 | h1
    · exact .inr fun y hy => h1.trans hy.2.1
    · exact .inl fun y hy => hy.2.2.trans (hx2 h1)
  have hdisj : Disjoint Lo Li :=
    disjoint_left.2 fun x hx hx' => hx.2 (Ioo_subset_Icc_self hx'.2)
  -- the functionals that read the outer factor in a basis
  let e := fun k => Module.finBasis ℂ (ChordSpace ℂ (Skeleton.circles n) k)
  let α : ℕ → ℕ → Type := fun k _ => Fin (Module.finrank ℂ (ChordSpace ℂ (Skeleton.circles n) k))
  let f : ∀ k l, α k l → (Fin k → ℝ) → ℂ := fun k _ q o => (e k).coord q (integrand γ k o)
  let ψ : ∀ k l, α k l → k + l = m → (ChordSpace ℂ Skeleton.circle l →ₗ[ℂ] ℂ) := fun k _ q hkl =>
    φ ∘ₗ ChordSpace.connectSumAt (.inl i) hkl ((e k) q)
  let g : ∀ k l, α k l → (Fin l → ℝ) → ℂ := fun k l q u =>
    if hkl : k + l = m then ψ k l q hkl (windowIntegrand γ' r i a b l u) else 0
  let F : ∀ m', (Fin m' → ℝ) → ℂ := fun m' t =>
    if hm : m' = m then φ (hm ▸ weightedIntegrand γ' r m' t) else 0
  have hexp : ∀ k (x : ChordSpace ℂ (Skeleton.circles n) k) l (hkl : k + l = m)
      (y : ChordSpace ℂ Skeleton.circle l),
      φ (ChordSpace.connectSumAt (.inl i) hkl x y) =
        ∑ q, (e k).coord q x * ψ k l q hkl y := by
    intro k x l hkl y
    conv_lhs => rw [← (e k).sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have hF : ∀ k l p, k + l = m → p ≤ k → ∀ x ∈ outerPiece Lo Li k p ×ˢ tuples Li l,
      F (k + l) (merge (insertBlock p) x) = ∑ q, f k l q x.1 * g k l q x.2 := by
    rintro k l p hkl hp ⟨o, u⟩ hx
    subst hkl
    simp only [F, g, f, dite_true]
    rw [h.weightedIntegrand_merge (insertBlock p) hx.1.1.2 hx.2.2
      (strictAnti_merge hsep hp hx).injective, hexp k _ l rfl]
  have hsub : ∀ k, tuples Lo k ⊆ simplex γ k := fun k o ho =>
    ⟨ho.1, fun j => (h.levels_eq _ (ho.2 j).2).1 (ho.2 j).1⟩
  have hf : ∀ k l q, k + l = m → IntegrableOn (f k l q) (tuples Lo k) := fun k l q _ =>
    ((hZ k ((e k).coord q)).1).mono_set (hsub k)
  have hg : ∀ k l q, k + l = m → IntegrableOn (g k l q) (tuples Li l) := fun k l q hkl => by
    simpa only [g, dif_pos hkl] using (hX l (ψ k l q hkl)).1
  obtain ⟨hint, hval⟩ := setIntegral_tuples_union (F := F) hsep hLo hLi hdisj m hF hf hg
  -- levels at the two ends of the band form a null set
  have hnull : ∀ (k : ℕ) (S : Set (Fin k → ℝ)),
      (∀ t ∈ S, ∃ j, t j = lo ∨ t j = hi) → volume S = 0 := by
    intro k S hS
    refine measure_mono_null (fun t ht => ?_) (measure_iUnion_null fun j : Fin k =>
      measure_union_null (Measure.pi_hyperplane (fun _ => volume) j lo)
        (Measure.pi_hyperplane (fun _ => volume) j hi))
    obtain ⟨j, hj⟩ := hS t ht
    exact mem_iUnion.2 ⟨j, hj⟩
  have hsimp' : tuples (Lo ∪ Li) m =ᵐ[volume] simplex γ' m := by
    refine ae_eq_set.2 ⟨hnull _ _ fun t ht => ?_, hnull _ _ fun t ht => ?_⟩
    · exact absurd ⟨ht.1.1, fun j => (ht.1.2 j).elim (fun h => h.1) fun h => h.1⟩ ht.2
    · by_contra hne
      push Not at hne
      refine ht.2 ⟨ht.1.1, fun j => ?_⟩
      by_cases hj : t j ∈ Icc lo hi
      · exact .inr ⟨ht.1.2 j, lt_of_le_of_ne hj.1 (Ne.symm (hne j).1),
          lt_of_le_of_ne hj.2 (hne j).2⟩
      · exact .inl ⟨ht.1.2 j, hj⟩
  have hFm : (fun t => φ (weightedIntegrand γ' r m t)) = F m := by
    funext t; simp [F]
  rw [hFm]
  refine ⟨(hint.congr_set_ae hsimp'.symm), ?_⟩
  rw [← setIntegral_congr_set hsimp', hval, Finset.mul_sum, UnframedCircleSeries.connectSumAt,
    map_sum, ← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal m)]
  refine Finset.sum_congr rfl fun kl _ => ?_
  obtain ⟨⟨k, l⟩, hmem⟩ := kl
  have hkl : k + l = m := Finset.mem_antidiagonal.1 hmem
  dsimp only
  rw [UnframedCircleSeries.component_mk, hexp k _ l hkl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hout : (e k).coord q (Z k) = prefactor k * ∫ o in tuples Lo k, f k l q o := by
    rw [(hZ k ((e k).coord q)).2]
    refine congrArg _ (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ?_ (hsub k) ?_)
    · exact (measurableSet_simplex h.smooth h.periodic k).nullMeasurableSet
    · rw [ae_iff]
      refine hnull _ _ fun o ho => ?_
      obtain ⟨⟨ho, hnot⟩, hne⟩ := Classical.not_imp.1 ho
      by_contra hb
      push Not at hb
      refine hnot ⟨ho.1, fun j => ?_⟩
      have hj : o j ∉ Icc lo hi := fun hj => hne (by
        rw [h.integrand_eq_zero ⟨lt_of_le_of_ne hj.1 (Ne.symm (hb j).1),
          lt_of_le_of_ne hj.2 (hb j).2⟩, map_zero])
      exact ⟨(h.levels_eq _ hj).2 (ho.2 j), hj⟩
  rw [hout, show ∫ u in tuples Li l, g k l q u =
      ∫ u in tuples Li l, ψ k l q hkl (windowIntegrand γ' r i a b l u) by simp [g, hkl],
    (hX l (ψ k l q hkl)).2]
  have hpre : prefactor m = prefactor k * prefactor l := by
    rw [prefactor, prefactor, prefactor, ← hkl, pow_add, mul_inv]
  rw [hpre]; ring

end IsBandInsertion

end Canon.Kontsevich
