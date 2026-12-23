import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart

/-!
# Polynomials whose variables have negative weights

The multiplicative group acts on a point of a prestack whose functions are polynomials. If the
variables have negative weights and the constants have weight zero, the functions of weight zero are
the constants, and each line has a generator on the inverse image of an open neighbourhood of each
point of the space of constants.

## Main results

* `DerivedGeometry.ClassicalPrestack.Scaling.eq_C_of_mem_functionWeight_zero`
* `DerivedGeometry.ClassicalPrestack.Scaling.exists_span_map_eq_top`: generators of lines.
-/

noncomputable section

open CategoryTheory LanglandsStatement

universe u

namespace DerivedGeometry.ClassicalPrestack.Scaling

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w : X.obj} (s : Scaling w) {A σ : Type*}
  [CommRing A] [Algebra k A]

/-- If the variables of polynomials have negative weights, polynomials of weight zero are
constant. -/
theorem eq_C_of_mem_functionWeight_zero (E : MvPolynomial σ A →ₐ[k] X.p.obj w)
    (hE : Function.Injective E) {ν : σ → ℤ} (hν : ∀ i, ν i < 0)
    (hX : ∀ i, E (.X i) ∈ s.functionWeight (ν i)) (hC : ∀ a, E (.C a) ∈ s.functionWeight 0)
    {p : MvPolynomial σ A} (hp : E p ∈ s.functionWeight 0) : p = .C (p.coeff 0) := by
  let wt (m : σ →₀ ℕ) : ℤ := m.sum fun i j => j * ν i
  have hwt {m} (hm : m ≠ 0) : wt m ≠ 0 := by
    refine (Finset.sum_neg (fun i hi => ?_) (Finsupp.support_nonempty_iff.2 hm)).ne
    exact mul_neg_of_pos_of_neg (Int.natCast_pos.2 (Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.1 hi))) (hν i)
  have hmon (m : σ →₀ ℕ) (c : A) : E (.monomial m c) ∈ s.functionWeight (wt m) := fun y a g => by
    have h : a ^ wt m = ∏ i ∈ m.support, (a ^ ν i) ^ m i :=
      (congrArg (zpowersHom _ a) (ofAdd_sum m.support _)).trans ((map_prod _ _ _).trans
        (Finset.prod_congr rfl fun i _ => (zpow_mul' a _ _).trans (zpow_natCast _ _)))
    rw [MvPolynomial.monomial_eq, h]
    simp only [Finsupp.prod, map_mul, map_prod, map_pow, hC c a g, hX _ a g, mul_pow,
      Finset.prod_mul_distrib, zpow_zero, Units.val_one, one_mul, Units.coe_prod,
      Units.val_pow_eq_pow_val]
    exact mul_left_comm _ _ _
  have hs {m n : ℤ} {x : X.p.obj w} (hx : x ∈ s.functionWeight m) :
      Finsupp.single m x n ∈ s.functionWeight n := by
    obtain rfl | h := eq_or_ne n m
    · rwa [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h]
      exact zero_mem _
  let F : ℤ →₀ X.p.obj w := ∑ m ∈ p.support, .single (wt m) (E (.monomial m (p.coeff m)))
  have hF (n : ℤ) : F n = ∑ m ∈ p.support, Finsupp.single (wt m) (E (.monomial m (p.coeff m))) n :=
    Finsupp.finsetSum_apply _ _ _
  have h : F = .single 0 (E p) := by
    refine s.eq_of_sum_eq (L := .trivial X) (fun n => ?_) (fun n => hs hp) ?_
    · exact (hF n ▸ sum_mem fun m _ => hs (hmon m _) : F n ∈ s.functionWeight n)
    · refine (map_sum (Finsupp.liftAddHom fun _ => AddMonoidHom.id (X.p.obj w)) _ _).trans ?_
      simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
      refine Eq.trans ?_ (Finsupp.sum_single_index rfl).symm
      rw [← map_sum, ← p.as_sum]
  exact hE (Finsupp.single_eq_same.symm.trans ((DFunLike.congr_fun h 0).symm.trans
    ((hF 0).trans ((Finset.sum_eq_single 0 (fun m _ hm => Finsupp.single_eq_of_ne (hwt hm).symm)
      fun h => by simp [MvPolynomial.notMem_support_iff.1 h]).trans Finsupp.single_eq_same))))

/-- **Lines have generators near each point** of polynomials whose variables have negative weights:
an element of the line generates where a constant polynomial is a unit that is one at the point. -/
theorem exists_span_map_eq_top [Infinite k] (E : MvPolynomial σ A ≃ₐ[k] X.p.obj w) {ν : σ → ℤ}
    (hν : ∀ i, ν i < 0) (hX : ∀ i, E (.X i) ∈ s.functionWeight (ν i))
    (hC : ∀ a, E (.C a) ∈ s.functionWeight 0) (L : StackLine X) (z : A →ₐ[k] k) :
    ∃ (l : L.module w) (f : A), z f = 1 ∧ ∀ ⦃y : X.obj⦄ (q : w ⟶ y),
      IsUnit ((X.p.map q).hom (E (.C f))) → Submodule.span (X.p.obj y) {L.map q l} = ⊤ := by
  let ev : MvPolynomial σ A →ₐ[k] k := MvPolynomial.aevalTower z fun _ => 0
  obtain ⟨a, g, e, hg⟩ := X.exists_lift_iso w (CommAlgCat.ofHom (ev.comp E.symm.toAlgHom))
  let e : k ≃ₐ[k] X.p.obj a := CommAlgCat.algEquivOfIso e
  have hgE (r : MvPolynomial σ A) : (X.p.map g).hom (E r) = e (ev r) :=
    (congrArg (fun f => f.hom (E r)) hg).trans (congrArg (fun r => e (ev r)) (E.symm_apply_apply r))
  have hgs : Function.Surjective (X.p.map g).hom := fun r => by
    obtain ⟨c, rfl⟩ := e.surjective r
    exact ⟨E (algebraMap k _ c), (hgE _).trans (congrArg e (ev.commutes c))⟩
  let S : Set (X.p.obj w) := Set.range (fun i => E (.X i)) ∪ (fun x => E (.C x)) '' RingHom.ker z
  have hS : ∀ r ∈ S, ∃ n, r ∈ s.functionWeight n := by
    rintro _ (⟨i, rfl⟩ | ⟨x, -, rfl⟩)
    exacts [⟨_, hX i⟩, ⟨0, hC x⟩]
  have hI : Ideal.span S = RingHom.ker (X.p.map g).hom := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact (hgE _).trans ((congrArg e (MvPolynomial.aevalTower_X _ _ i)).trans (map_zero e))
      · exact (hgE _).trans ((congrArg e ((MvPolynomial.aevalTower_C _ _ x).trans hx)).trans
          (map_zero e))
    · have h (r : MvPolynomial σ A) : E (r - .C (algebraMap k A (ev r))) ∈ Ideal.span S := by
        induction r using MvPolynomial.induction_on with
        | C x =>
          rw [← MvPolynomial.C_sub]
          refine Ideal.subset_span (.inr ⟨_, ?_, rfl⟩)
          exact (map_sub _ _ _).trans (sub_eq_zero.2 ((MvPolynomial.aevalTower_C _ _ x).symm.trans
            (z.commutes _).symm))
        | add p q hp hq =>
          rw [map_add ev, map_add, MvPolynomial.C_add, add_sub_add_comm, map_add]
          exact add_mem hp hq
        | mul_X p i =>
          rw [map_mul, MvPolynomial.aevalTower_X, mul_zero, map_zero, MvPolynomial.C_0, sub_zero,
            map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl ⟨i, rfl⟩))
      obtain ⟨r, rfl⟩ := E.surjective r
      have h1 : ev r = 0 := e.injective ((hgE r).symm.trans (hr.trans (map_zero e).symm))
      simpa [h1] using h r
  have : IsDomain (X.p.obj a) := e.symm.toMulEquiv.isDomain _
  have : UniqueFactorizationMonoid (X.p.obj a) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  obtain ⟨ε⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (X.p.obj a) (L.module a))
  have h₀ : Submodule.span (X.p.obj a) {ε.symm 1} = ⊤ :=
    Submodule.eq_top_iff'.2 fun x => Submodule.mem_span_singleton.2
      ⟨ε x, by rw [← map_smul, smul_eq_mul, mul_one, ε.symm_apply_apply]⟩
  obtain ⟨m, l, hl, hl₀⟩ := s.exists_mem_lineWeight_of_surjective g hgs (fun y v h r hr => by
    have h1 : RingHom.ker (X.p.map g).hom ≤ RingHom.ker (X.p.map (s.smul v (g ≫ h))).hom := by
      refine hI ▸ Ideal.span_le.2 fun r hr => ?_
      obtain ⟨n, hn⟩ := hS r hr
      have h2 : r ∈ RingHom.ker (X.p.map g).hom := hI ▸ Ideal.subset_span hr
      refine (hn v (g ≫ h)).trans ?_
      rw [Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, show _ = _ from h2, map_zero,
        mul_zero]
    exact h1 hr) h₀
  obtain ⟨φ, hφ, hφ₁⟩ := exists_dual_mem_functionWeight_zero (s := fun _ : Unit => s)
    (fun _ _ => .refl s) (fun _ => ⟨m, hl⟩) g hgs (hl₀ ▸ h₀) (fun _ => hS) hI
  obtain ⟨p, hp⟩ := E.surjective (φ l)
  have h := s.eq_C_of_mem_functionWeight_zero E.toAlgHom E.injective hν hX hC (hp ▸ hφ ())
  refine ⟨l, p.coeff 0, e.injective ?_, fun y q hq => span_singleton_eq_top
    (σ := (X.p.map q).hom.toRingHom) (L.map q) (L.map_smul q) (L.span_range_map q) l φ
      (hp.symm.trans (congrArg E h) ▸ hq)⟩
  rw [← MvPolynomial.aevalTower_C z (fun _ => 0), ← h, ← hgE, hp, hφ₁, map_one]

end DerivedGeometry.ClassicalPrestack.Scaling
