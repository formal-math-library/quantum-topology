import Canon.Lemmas.WebsterWilliamson.GaloisDescent.SchemeSections

/-!
# Inverse images of locally constant sheaves

Let `k` be a finite field with algebraic closure `F`. A sheaf over `k` is locally constant on a
subset of a scheme if and only if its inverse image is locally constant on the inverse image of the
subset.

## Main results

* `WebsterWilliamson.QuotientStack.isLocallyConstantOn_levelImage`
* `WebsterWilliamson.QuotientStack.exists_isLocallyConstantOn_inter`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale Chart.Model

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)} {m : ℕ} {p p' : LisseEtale S F}
  {q r : LisseEtale S k}

/-- If a sheaf over `k` is locally constant on a subset of a scheme `q`, then its inverse image is
locally constant on the inverse image of the subset in every scheme that is étale over the extension
of scalars of `q`. -/
theorem isLocallyConstantOn_levelImage {Z : Set (PrimeSpectrum q.ring)}
    (h : Weil.IsLocallyConstantOn (K.obj (op m)) Z) {f : p ⟶ (extendFunctor F).obj q}
    (hf : LisseEtale.IsEtale f) : Weil.IsLocallyConstantOn (levelImage F K m)
      {T | projection q (T.comap f.algHom.toRingHom) ∈ Z} := fun P hP ↦ by
  obtain ⟨r, e, he, ⟨y, hy⟩, V, hV, h⟩ := h _ hP
  obtain ⟨y', hy', -⟩ := exists_projection_eq he _ y hy.symm
  obtain ⟨p₁, a, b, P₁, ha, hab, hP₁, -⟩ := he.extendFunctor.exists_pullback P y' hy'.symm
  have hb : LisseEtale.IsEtale b := .of_comp he.extendFunctor (hab ▸ ha.comp hf)
  let φ := pullSection K m b
  refine ⟨p₁, a, ha, ⟨P₁, hP₁⟩, V.map φ, inferInstanceAs (Finite (φ '' V)),
    fun p₂ g hg t T hT ↦ ?_⟩
  obtain ⟨p₃, c, M₀, s₀, hc, ⟨T, rfl⟩, hs₀⟩ := exists_pullSection_eq t T
  obtain ⟨M, i, u, hi, hu⟩ := exists_toExtend_comp_eq m M₀.toExtend (c ≫ g ≫ b)
  have hu' : LisseEtale.IsEtale u := isEtale_of_comp (hu ▸ hc.comp (hg.comp hb))
  let s := (K.obj (op m)).obj.map i.op s₀
  let x := projection _ (T.comap M.toExtend.algHom.toRingHom)
  have key (v : (K.obj (op m)).obj.obj (op r)) : Weil.VanishesAt (levelImage F K m)
      (t - (levelImage F K m).obj.map g.op (φ v)) (T.comap c.algHom.toRingHom) ↔
        Weil.VanishesAt (K.obj (op m)) (s - (K.obj (op m)).obj.map u.op v) x := by
    refine Iff.trans ?_ (vanishesAt_pullSection_iff M.isEtale_toExtend)
    rw [map_sub, pullSection_map, hi, hs₀, pullSection_map, hu, ← map_pullSection,
      ← map_pullSection, ← map_sub]
    exact ⟨Weil.vanishesAt_map c, Weil.vanishesAt_of_map hc⟩
  have w : M.toExtend ≫ (extendFunctor F).map (u ≫ e) = c ≫ (g ≫ a) ≫ f := by
    rw [Functor.map_comp, reassoc_of% hu, ← hab, Category.assoc]
  obtain ⟨v, hv, hv'⟩ := h M.scheme u hu' s x (by
    rw [comap_projection w]
    exact hT)
  refine ⟨⟨φ v, v, v.2, rfl⟩, (key v).2 hv, ?_⟩
  rintro ⟨_, w, hw, rfl⟩ hw'
  exact Subtype.ext (congrArg φ congr(($(hv' ⟨w, hw⟩ ((key w).1 hw'))).1))

/-- Near a point, finitely many sections of the inverse image come from one model. -/
theorem exists_forall_pullSection_eq {V : Set ((levelImage F K m).obj.obj (op p))} (hV : V.Finite)
    (T : PrimeSpectrum p.ring) : ∃ (p' : LisseEtale S F) (f : p' ⟶ p) (M : (p'.toChart m).Model),
      LisseEtale.IsEtale f ∧ T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∀ x ∈ V, ∃ s, pullSection K m M.toExtend s = (levelImage F K m).obj.map f.op x := by
  induction V, hV using Set.Finite.induction_on with
  | empty =>
    obtain ⟨M⟩ := Chart.nonempty_model (p.toChart m)
    exact ⟨p, 𝟙 p, M, .id, ⟨T, rfl⟩, fun x hx ↦ hx.elim⟩
  | @insert x V _ _ h =>
    obtain ⟨p₁, f₁, M₁, hf₁, ⟨T, rfl⟩, h₁⟩ := h
    obtain ⟨p₂, f₂, M₂, s₂, hf₂, ⟨T, rfl⟩, hs₂⟩ :=
      exists_pullSection_eq ((levelImage F K m).obj.map f₁.op x) T
    obtain ⟨M, i, j, hi, hj⟩ := exists_toExtend_comp_eq m (f₂ ≫ M₁.toExtend) M₂.toExtend
    refine ⟨p₂, f₂ ≫ f₁, M, hf₂.comp hf₁, ⟨T, rfl⟩, ?_⟩
    rintro y (rfl | hy)
    · exact ⟨(K.obj (op m)).obj.map j.op s₂, by rw [pullSection_map, hj, hs₂, sheaf_map_comp]⟩
    · obtain ⟨s, hs⟩ := h₁ y hy
      exact ⟨(K.obj (op m)).obj.map i.op s, by
        rw [pullSection_map, hi, ← map_pullSection, hs, sheaf_map_comp]⟩

omit [Fintype k] [S.IsAlgebraic] [Algebra.IsAlgebraic k F] in
theorem exists_isEtale_range_subset [Algebra.IsSeparable k F] {p : LisseEtale S F}
    {U : Set (PrimeSpectrum p.ring)} (hU : IsOpen U) {T : PrimeSpectrum p.ring} (hT : T ∈ U) :
    ∃ (p' : LisseEtale S F) (f : p' ⟶ p), LisseEtale.IsEtale f ∧
      T ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ⊆ U := by
  obtain ⟨_, ⟨d, rfl⟩, hd, hdU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hT hU
  let A := Localization.Away d
  have : Algebra.Etale p.ring A := .of_isLocalizationAway d
  have h := PrimeSpectrum.localization_away_comap_range A d
  exact ⟨p.ofEtale A, p.ofEtaleMap A, p.isEtale_ofEtaleMap A, h.ge hd, h.le.trans hdU⟩

/-- Let the inverse image of a sheaf over `k` be locally constant on a subset `Z'` of the extension
of scalars of a scheme. If `Z'` contains the inverse image of `Z` near a point, then the sheaf is
locally constant on `Z` near the image of the point. -/
theorem exists_isLocallyConstantOn_inter {Z : Set (PrimeSpectrum q.ring)}
    {Z' U : Set (PrimeSpectrum ((extendFunctor F).obj q).ring)}
    (h : Weil.IsLocallyConstantOn (levelImage F K m) Z') (hU : IsOpen U)
    (hZ : ∀ T ∈ U, projection q T ∈ Z → T ∈ Z') {P : PrimeSpectrum ((extendFunctor F).obj q).ring}
    (hP : P ∈ Z') (hP' : P ∈ U) : ∃ U' : Set (PrimeSpectrum q.ring), IsOpen U' ∧
      projection q P ∈ U' ∧ Weil.IsLocallyConstantOn (K.obj (op m)) (Z ∩ U') := by
  obtain ⟨p₁, a, ha, ⟨P, rfl⟩, V, hV, h⟩ := h P hP
  obtain ⟨p₂, b, hb, ⟨P, rfl⟩, hbU⟩ := exists_isEtale_range_subset
    (hU.preimage (PrimeSpectrum.continuous_comap a.algHom.toRingHom)) hP'
  obtain ⟨p₃, c, M₀, hc, ⟨P, rfl⟩, hM⟩ :=
    exists_forall_pullSection_eq ((levelImage F K m).obj.map b.op '' V).toFinite P
  obtain ⟨M, i, e, hi, he⟩ := exists_toExtend_comp_eq m M₀.toExtend (c ≫ b ≫ a)
  have he' : LisseEtale.IsEtale e := isEtale_of_comp (he ▸ hc.comp (hb.comp ha))
  let φ := pullSection K m M.toExtend
  have hφ : Function.Injective φ := pullSection_toExtend_injective M
  let V' : Submodule R ((levelImage F K m).obj.obj (op p₃)) :=
    V.map ((levelImage F K m).obj.map (c ≫ b).op).hom
  have hV' : Finite V' := inferInstanceAs (Finite (((levelImage F K m).obj.map (c ≫ b).op) '' V))
  have hV₀ : Finite (V'.comap φ) := (Set.Finite.preimage hφ.injOn V'.carrier.toFinite).to_subtype
  refine ⟨Set.range (PrimeSpectrum.comap e.algHom.toRingHom),
    (Weil.isOpenMap_spectrumMap he').isOpen_range,
    ⟨projection _ (P.comap M.toExtend.algHom.toRingHom), comap_projection he P⟩, ?_⟩
  rintro _ ⟨-, x, rfl⟩
  refine ⟨M.scheme, e, he', ⟨x, rfl⟩, V'.comap φ, hV₀, fun r g hg t T hT ↦ ?_⟩
  obtain ⟨T₁, hT₁⟩ := M.projection_comap_surjective (T.comap g.algHom.toRingHom)
  obtain ⟨T₂, hT₂, rfl⟩ := exists_projection_eq hg _ T hT₁
  obtain ⟨p₄, d, f, T₃, hd, hdf, rfl, rfl⟩ := hg.extendFunctor.exists_pullback T₁ T₂ hT₂.symm
  have hf : LisseEtale.IsEtale f := .of_comp hg.extendFunctor (hdf ▸ hd.comp M.isEtale_toExtend)
  have key {s : (K.obj (op m)).obj.obj (op M.scheme)} {v : (levelImage F K m).obj.obj (op p₁)}
      (hs : φ s = (levelImage F K m).obj.map (c ≫ b).op v) : Weil.VanishesAt (levelImage F K m)
        (pullSection K m f t - (levelImage F K m).obj.map (d ≫ c ≫ b).op v) T₃ ↔
          Weil.VanishesAt (K.obj (op m)) (t - (K.obj (op m)).obj.map g.op s)
            (projection r (T₃.comap f.algHom.toRingHom)) := by
    rw [← vanishesAt_pullSection_iff hf, map_sub, pullSection_map, ← hdf, ← map_pullSection,
      sheaf_map_comp, ← hs]
  have hT₃ : T₃.comap ((d ≫ c ≫ b) ≫ a).algHom.toRingHom ∈ Z' := by
    have w : f ≫ (extendFunctor F).map (g ≫ e) = (d ≫ c ≫ b) ≫ a := by
      rw [Functor.map_comp, ← reassoc_of% hdf, he, Category.assoc, Category.assoc]
    refine hZ _ (hbU ⟨T₃.comap (d ≫ c).algHom.toRingHom, rfl⟩) ?_
    exact comap_projection w T₃ ▸ hT.1
  obtain ⟨v, hv, hv'⟩ := h p₄ (d ≫ c ≫ b) (hd.comp (hc.comp hb)) (pullSection K m f t) T₃ hT₃
  obtain ⟨s₀, hs₀⟩ := hM _ ⟨v, v.2, rfl⟩
  have hs : φ ((K.obj (op m)).obj.map i.op s₀) = (levelImage F K m).obj.map (c ≫ b).op v := by
    rw [pullSection_map, hi, hs₀, sheaf_map_comp]
  refine ⟨⟨_, v, v.2, hs.symm⟩, (key hs).1 hv, ?_⟩
  rintro ⟨s', w, hw, hs'⟩ hw'
  refine Subtype.ext (hφ (hs'.symm.trans (Eq.trans ?_ hs.symm)))
  exact congrArg (fun v : V ↦ (levelImage F K m).obj.map (c ≫ b).op v)
    (hv' ⟨w, hw⟩ ((key hs'.symm).2 hw'))

end WebsterWilliamson.QuotientStack
