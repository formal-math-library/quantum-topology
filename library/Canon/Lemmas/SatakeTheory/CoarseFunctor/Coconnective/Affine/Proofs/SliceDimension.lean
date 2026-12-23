import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.SatakeTheory.Values.FiniteFibreDimension

/-!
# The dimension of slices over a chart

Let a point `t` of a prestack in groupoids have a coproduct with every point.  The coproduct of a
point `q` of finite type with `t` has dimension at most that of `q` plus that of the coproduct of
`t` with itself: over a rational point of `q` that `t` reaches it injects into the latter.  So the
slice at `t` of a map of prestacks has fibres of bounded dimension.  A point with finite rational
fibres has no larger dimension than a second one under the same point over a field, if one point of
finite type lies under both.

## Main results

* `SatakeTheory.ringKrullDim_le_of_common_source`: dimensions of two points;
* `SatakeTheory.ringKrullDim_coproduct_le`: the dimension of a coproduct;
* `SatakeTheory.exists_slicePoint`: points of slices.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- Inside an affine domain an algebra of finite type has no larger dimension. -/
theorem ringKrullDim_le_of_injective {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) : ringKrullDim A ≤ ringKrullDim B := by
  have : IsDomain A := hf.isDomain f.toRingHom
  obtain ⟨m, hm, hm'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  obtain ⟨n, hn, hn'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := B)
  have h := trdeg_le_of_injective f hf
  rw [hm, hn] at h
  rw [hm', hn']
  exact_mod_cast h

variable [IsAlgClosed k]

/-- **The dimension is at most that of the base plus that of the rational fibres.** -/
theorem ringKrullDim_le_add_of_fibres {R E : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing E] [Algebra k E] [Algebra.FiniteType k E] (f : R →ₐ[k] E)
    {d : ℕ} (h : ∀ x : E →ₐ[k] k, ringKrullDim (E ⧸ (RingHom.ker (x.comp f)).map f) ≤ d) :
    ringKrullDim E ≤ ringKrullDim R + d := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsNoetherianRing E := Algebra.FiniteType.isNoetherianRing k E
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro M hM
  obtain ⟨x, rfl⟩ := exists_algHom_ker_eq (k := k) M
  let _ : Algebra R E := f.toRingHom.toAlgebra
  let p := RingHom.ker (x.comp f)
  have hp : p.IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker x).LiesOver p := ⟨rfl⟩
  have hle := Ideal.height_le_height_add_of_liesOver p (RingHom.ker x)
  have hker : RingHom.ker (Ideal.Quotient.mk (p.map (algebraMap R E))) ≤ RingHom.ker x := by
    rw [Ideal.mk_ker, Ideal.map_le_iff_le_comap]
    exact fun r hr => hr
  have hne : (RingHom.ker x).map (Ideal.Quotient.mk (p.map (algebraMap R E))) ≠ ⊤ := fun hT =>
    hM.ne_top ((Ideal.map_eq_top_iff_of_ker_le _ hker
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)).1 hT)
  have h₁ := (Ideal.height_le_ringKrullDim_of_ne_top hne).trans (h x)
  have h₂ := Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top
  calc ((RingHom.ker x).height : WithBot ℕ∞) ≤ _ := WithBot.coe_le_coe.2 hle
    _ = (p.height : WithBot ℕ∞) + _ := WithBot.coe_add _ _
    _ ≤ ringKrullDim R + d := add_le_add h₂ h₁

variable {Z V : ClassicalPrestack k}

/-- **A point with finite rational fibres has no larger dimension than a second one** that comes
from a point of finite type under both, if they map to one point over a field. -/
theorem ringKrullDim_le_of_common_source {a p z u : Z.obj} [IsDomain (Z.p.obj a)]
    [Algebra.FiniteType k (Z.p.obj a)] [Algebra.FiniteType k (Z.p.obj p)]
    [Algebra.FiniteType k (Z.p.obj u)] (hfin : HasFiniteRationalFibres Z a)
    (hz : IsField (Z.p.obj z)) (φ : a ⟶ z) (hφ : Function.Injective (Z.p.map φ).hom) (χ : p ⟶ z)
    (i : u ⟶ a) (j : u ⟶ p) (h : i ≫ φ = j ≫ χ) :
    ringKrullDim (Z.p.obj a) ≤ ringKrullDim (Z.p.obj p) := by
  let f := (Z.p.map i).hom
  have hf : ∀ g : Z.p.obj u →ₐ[k] k, Finite {x : Z.p.obj a →ₐ[k] k // x.comp f = g} := fun g => by
    obtain ⟨u₀, m, e, hm⟩ := exists_pushforward u (A := CommAlgCat.of k k) (CommAlgCat.ofHom g)
    have := hfin u₀ ⟨e⟩
    refine Finite.of_injective (β := {f : Z.p.obj a ⟶ Z.p.obj u₀ // ∃ ψ : a ⟶ u₀, Z.p.map ψ = f})
      (fun x => ⟨CommAlgCat.ofHom x.1 ≫ e.inv, ?_⟩) fun x y hxy => Subtype.ext ?_
    · obtain ⟨ψ, ⟨hψ, -⟩, -⟩ := Z.existsUnique_factor i m (CommAlgCat.ofHom x.1 ≫ e.inv) (by
        rw [← Category.assoc, Iso.comp_inv_eq, hm]
        exact CommAlgCat.hom_ext x.2)
      exact ⟨ψ, hψ⟩
    · exact congrArg CommAlgCat.Hom.hom ((cancel_mono e.inv).1 (congrArg Subtype.val hxy))
  let _ : Field (Z.p.obj z) := hz.toField
  let P := RingHom.ker (Z.p.map χ).hom
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hker : (⊥ : Ideal (Z.p.obj a)).comap f = P.comap (Z.p.map j).hom := by
    ext x
    have hx : (Z.p.map φ).hom (f x) = (Z.p.map χ).hom ((Z.p.map j).hom x) := by
      have := (Z.p.map_comp i φ).symm.trans ((congrArg Z.p.map h).trans (Z.p.map_comp j χ))
      exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom this) x
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_comap, RingHom.mem_ker, ← hx]
    exact (map_eq_zero_iff _ hφ).symm
  have hle := ringKrullDim_quotient_le_of_finite_rationalFibres f hf ⊥
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (Z.p.obj a)), hker] at hle
  have hft : ∀ {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A),
      Algebra.FiniteType k (A ⧸ I) := fun I =>
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  have := hft P
  have := hft (P.comap (Z.p.map j).hom)
  exact hle.trans ((ringKrullDim_le_of_injective (Ideal.quotientMapₐ P (Z.p.map j).hom le_rfl)
    (Ideal.quotientMap_injective)).trans (ringKrullDim_quotient_le P))

omit [IsAlgClosed k] in
/-- Two morphisms over one map of algebras are equal if their composites with one are. -/
theorem hom_ext_of_comp_eq {a b c : V.obj} (i : a ⟶ b) {f g : b ⟶ c} (h : i ≫ f = i ≫ g)
    (hp : V.p.map f = V.p.map g) : f = g :=
  (V.existsUnique_factor i (i ≫ f) (V.p.map f) (V.p.map_comp i f).symm).unique ⟨rfl, rfl⟩
    ⟨hp.symm, h.symm⟩

/-- **The dimension of the coproduct of two points** is at most that of the first one plus that of
the coproduct of the second one with itself. -/
theorem ringKrullDim_coproduct_le {q t c c₀ : V.obj} [Algebra.FiniteType k (V.p.obj q)]
    [Algebra.FiniteType k (V.p.obj c)] [Algebra.FiniteType k (V.p.obj c₀)] {m : q ⟶ c} {n : t ⟶ c}
    (hc : ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g)
    {m₀ n₀ : t ⟶ c₀}
    (hc₀ : ∀ {y : V.obj} (f g : t ⟶ y), ∃! s : c₀ ⟶ y, m₀ ≫ s = f ∧ n₀ ≫ s = g) {d : ℕ}
    (hd : ringKrullDim (V.p.obj c₀) ≤ d) :
    ringKrullDim (V.p.obj c) ≤ ringKrullDim (V.p.obj q) + d := by
  refine ringKrullDim_le_add_of_fibres (V.p.map m).hom fun x => ?_
  let f := (V.p.map m).hom
  let I := (RingHom.ker (x.comp f)).map f
  let E := V.p.obj c ⧸ I
  have hE : Algebra.FiniteType k E := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I)
    (Ideal.Quotient.mkₐ_surjective k I)
  obtain ⟨e, μ, ε, hμ⟩ := exists_pushforward c (A := CommAlgCat.of k E)
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  obtain ⟨q₀, ν, ε₀, hν⟩ := exists_pushforward q (A := CommAlgCat.of k k)
    (CommAlgCat.ofHom (x.comp f))
  obtain ⟨τ, ⟨hpτ, hτ⟩, -⟩ := V.existsUnique_factor ν (m ≫ μ)
    (ε₀.hom ≫ CommAlgCat.ofHom (Algebra.ofId k E) ≫ ε.inv) (by
      rw [reassoc_of% hν, ← Category.assoc, Iso.comp_inv_eq, V.p.map_comp, Category.assoc, hμ]
      refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
      refine (Ideal.Quotient.eq.2 ?_).symm
      have hr : r - algebraMap k _ (x (f r)) ∈ RingHom.ker (x.comp f) := by
        simp [RingHom.mem_ker]
      have h := Ideal.mem_map_of_mem f hr
      rw [map_sub, AlgHom.commutes] at h
      exact h)
  have hρ : ∀ z : E →ₐ[k] k, ∃ ρ : e ⟶ q₀, V.p.map ρ = ε.hom ≫ CommAlgCat.ofHom z ≫ ε₀.inv ∧
      τ ≫ ρ = 𝟙 q₀ := fun z => by
    obtain ⟨ρ, hρ, -⟩ := V.existsUnique_factor τ (𝟙 q₀) (ε.hom ≫ CommAlgCat.ofHom z ≫ ε₀.inv) (by
      have hz : CommAlgCat.ofHom (Algebra.ofId k E) ≫ CommAlgCat.ofHom z = 𝟙 (CommAlgCat.of k k) :=
        CommAlgCat.hom_ext (Subsingleton.elim _ _)
      rw [hpτ, Category.assoc, Category.assoc, ε.inv_hom_id_assoc, reassoc_of% hz,
        ε₀.hom_inv_id, V.p.map_id])
    exact ⟨ρ, hρ⟩
  choose ρ hρ hτρ using hρ
  let x' : E →ₐ[k] k := Ideal.Quotient.liftₐ I x fun a ha =>
    (Ideal.map_le_iff_le_comap.2 fun r hr => hr : I ≤ RingHom.ker x) ha
  obtain ⟨g, ⟨hg₁, hg₂⟩, -⟩ := hc₀ (n ≫ μ) ((n ≫ μ ≫ ρ x') ≫ τ)
  refine (ringKrullDim_le_of_finite_rationalFibres (V.p.map g ≫ ε.hom).hom fun w => ?_).trans hd
  refine @Finite.of_subsingleton _ ⟨fun ⟨z, hz⟩ ⟨z', hz'⟩ => Subtype.ext ?_⟩
  have hσ : g ≫ ρ z = g ≫ ρ z' := hom_ext_of_comp_eq n₀ (by
      rw [reassoc_of% hg₂, reassoc_of% hg₂, hτρ, hτρ]) (by
      rw [V.p.map_comp, V.p.map_comp, hρ, hρ, ← Category.assoc, ← Category.assoc,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ ε₀.inv) (CommAlgCat.hom_ext (hz.trans hz'.symm)))
  have hμρ : μ ≫ ρ z = μ ≫ ρ z' := (hc ν (n ≫ μ ≫ ρ z)).unique
    ⟨by rw [← Category.assoc, ← hτ, Category.assoc, hτρ, Category.comp_id], rfl⟩
    ⟨by rw [← Category.assoc, ← hτ, Category.assoc, hτρ, Category.comp_id], by
      rw [← Category.assoc, ← Category.assoc, ← hg₁, Category.assoc, Category.assoc, hσ]⟩
  refine Ideal.Quotient.algHom_ext k ?_
  have h := congrArg V.p.map hμρ
  rw [V.p.map_comp, V.p.map_comp, hρ, hρ, reassoc_of% hμ, reassoc_of% hμ, ← Category.assoc,
    ← Category.assoc, cancel_mono] at h
  exact congrArg CommAlgCat.Hom.hom h

/-- **Points of slices over a chart.**  A point of `W` of finite type under the image of a point of
the slice of `F : W ⟶ V` at a chart `t` is under that of a point of the slice of finite type, of
dimension at most `d` more, and under the given one. -/
theorem exists_slicePoint {W : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    {t : V.obj} [Algebra.FiniteType k (V.p.obj t)]
    (ht : ∀ q : V.obj, ∃ (c : V.obj) (m : q ⟶ c) (n : t ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g) :
    ∃ d : ℕ, ∀ (w : W.obj) (z : (LanglandsSpectral.sliceTotal F t).obj),
      Algebra.FiniteType k (W.p.obj w) → (w ⟶ z.1) →
        ∃ p : (LanglandsSpectral.sliceTotal F t).obj, Algebra.FiniteType k (W.p.obj p.1) ∧
          ringKrullDim (W.p.obj p.1) ≤ ringKrullDim (W.p.obj w) + d ∧ Nonempty (p ⟶ z) := by
  have hft : ∀ {a b : V.obj} (m : a ⟶ b), Algebra.FiniteType k (V.p.obj a) →
      (V.p.map m).hom.toRingHom.Smooth → Algebra.FiniteType k (V.p.obj b) := fun m ha hm => by
    have h := (RingHom.FiniteType.of_finitePresentation hm.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 ha)
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h
    exact RingHom.finiteType_algebraMap.1 h
  obtain ⟨c₀, m₀, n₀, h₀, hc₀⟩ := ht t
  have := hft m₀ inferInstance h₀
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (V.p.obj c₀) ≤ d := by
    rcases subsingleton_or_nontrivial (V.p.obj c₀) with h | h
    · exact ⟨0, by rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le⟩
    · obtain ⟨d, hd⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := V.p.obj c₀)
      exact ⟨d, hd.le⟩
  refine ⟨d, fun w z hw μ => ?_⟩
  have hFw : Algebra.FiniteType k (V.p.obj (F.obj w)) := (F.w_obj w).symm ▸ hw
  obtain ⟨c, m, n, hm, hc⟩ := ht (F.obj w)
  have hcft := hft m hFw hm
  obtain ⟨s, ⟨hs₁, hs₂⟩, -⟩ := hc (F.map μ) z.2
  obtain ⟨w', ν, e, hν⟩ := exists_pushforward w (eqToHom (F.w_obj w).symm ≫ V.p.map m)
  have hFν : V.p.map (F.map ν) = V.p.map m ≫ e.inv ≫ eqToHom (F.w_obj w').symm := by
    have h := Functor.congr_hom F.w ν
    change V.p.map (F.map ν) = _ at h
    rw [h, (Iso.eq_comp_inv e).2 hν]
    simp
  obtain ⟨ω, ⟨hω, hmω⟩, -⟩ := V.existsUnique_factor m (F.map ν) (e.inv ≫ eqToHom (F.w_obj w').symm)
    hFν.symm
  obtain ⟨χ, ⟨hχ, hνχ⟩, -⟩ := W.existsUnique_factor ν μ
    (e.hom ≫ V.p.map s ≫ eqToHom (F.w_obj z.1)) (by
      have h := Functor.congr_hom F.w μ
      change V.p.map (F.map μ) = _ at h
      rw [reassoc_of% hν, ← V.p.map_comp_assoc, hs₁, h]
      simp)
  have hsχ : ω ≫ F.map χ = s := hom_ext_of_comp_eq m
    (by rw [← Category.assoc, hmω, ← F.map_comp, hνχ, hs₁]) (by
      have h := Functor.congr_hom F.w χ
      change V.p.map (F.map χ) = _ at h
      rw [V.p.map_comp, hω, h, hχ]
      simp)
  refine ⟨⟨w', n ≫ ω⟩, Algebra.FiniteType.equiv hcft (CommAlgCat.algEquivOfIso e).symm,
    (ringKrullDim_eq_of_ringEquiv (CommAlgCat.algEquivOfIso e).toRingEquiv).le.trans ?_,
    ⟨CategoryOfElements.homMk _ _ χ ?_⟩⟩
  · have := ringKrullDim_coproduct_le hc hc₀ hd
    rwa [F.w_obj w] at this
  · change (n ≫ ω) ≫ F.map χ = z.2
    rw [Category.assoc, hsχ, hs₂]

end SatakeTheory

end
