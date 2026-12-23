import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicConstant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChartConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeEtale

/-!
# Constructible sheaves on the charts give constructible `ℓ`-adic sheaves

The projective system of a sheaf on the charts is a constructible `ℓ`-adic sheaf on the lisse-étale
site, if the sheaf satisfies the corresponding conditions on the charts.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

open QuotientStack QuotientStack.LisseEtale

variable {M : WeilSheaf S F R} {p q : LisseEtale S F} {i : ℕ}

theorem vanishesAt_levelSheaf_iff (s : M.obj.obj (op (p.toChart i))) (P : PrimeSpectrum p.ring) :
    Weil.VanishesAt (levelSheaf M i) s P ↔ VanishesAt M s P := by
  refine ⟨fun ⟨q, f, hf, hP, h⟩ ↦ ⟨q.toChart i, chartMap f le_rfl, isEtale_chartMap hf, hP, h⟩,
    fun ⟨q, f, hf, hP, h⟩ ↦ ?_⟩
  obtain ⟨q', f', e, hf', -, he, hP'⟩ := exists_scheme hf
  refine ⟨q', f', hf', hP' hP, ?_⟩
  have h' : M.obj.map (chartMap f' le_rfl).op s = M.obj.map e.hom.op (M.obj.map f.op s) :=
    (congrArg (fun f ↦ M.obj.map f.op s) he.symm).trans congr($(M.obj.map_comp f.op e.hom.op) s)
  exact h'.trans ((congrArg (M.obj.map e.hom.op) h).trans (map_zero _))

theorem isLocallyConstantOn_levelSheaf {Z : Set (PrimeSpectrum p.ring)}
    (h : IsLocallyConstantOn M (p := p.toChart i) Z) :
    Weil.IsLocallyConstantOn (levelSheaf M i) Z := fun P hP ↦ by
  obtain ⟨q, f, hf, hP, V, hV, h⟩ := h P hP
  obtain ⟨q', f', e, hf', he, h', hP'⟩ := exists_scheme hf
  let φ : M.obj.obj (op q) →ₗ[R] M.obj.obj (op (q'.toChart i)) := (M.obj.map e.hom.op).hom
  refine ⟨q', f', hf', hP' hP, V.map φ, inferInstanceAs (Finite (φ '' V)), fun r g hg t T hT ↦ ?_⟩
  let t' : M.obj.obj (op (r.toChart i)) := t
  have hg' := (isEtale_chartMap (i := i) hg).comp he
  have h₁ : (chartMap g (le_refl i) ≫ e.hom) ≫ f = chartMap (g ≫ f') le_rfl := by
    rw [Category.assoc, h', chartMap_comp]
  have h₂ : ((chartMap g (le_refl i) ≫ e.hom) ≫ f).algHom = (g ≫ f').algHom :=
    congrArg Chart.Hom.algHom h₁
  have key (v : M.obj.obj (op q)) : VanishesAt M (p := r.toChart i)
      (t' - M.obj.map (chartMap g (le_refl i) ≫ e.hom).op v) T ↔
        Weil.VanishesAt (levelSheaf M i) (t - (levelSheaf M i).obj.map g.op (φ v)) T := by
    refine Iff.trans ?_ (vanishesAt_levelSheaf_iff _ _).symm
    exact iff_of_eq (congrArg (fun s ↦ VanishesAt M (p := r.toChart i) (t' - s) T)
      congr($(M.obj.map_comp e.hom.op (chartMap g (le_refl i)).op) v))
  obtain ⟨v, hv, hv'⟩ := h (r.toChart i) _ hg' t T (by
    rw [h₂]
    exact hT)
  refine ⟨⟨φ v, v, v.2, rfl⟩, (key v).1 hv, ?_⟩
  rintro ⟨_, u, hu, rfl⟩ hu'
  exact Subtype.ext (congrArg φ congr(($(hv' ⟨u, hu⟩ ((key u).2 hu'))).1))

variable {ℓ : ℕ}

theorem vanishesAt_smul (hM : ∀ {p q : Chart S F} (f : p ⟶ q), IsReduction ℓ M f) {q : Chart S F}
    (s : M.obj.obj (op q)) (P : PrimeSpectrum q.ring) : VanishesAt M ((ℓ : R) ^ q.level • s) P := by
  have h := ((hM (𝟙 q) P).2 ((ℓ : R) ^ q.level • s)).2 ⟨q, 𝟙 q, s, .id, ⟨P, rfl⟩,
    congr($(M.obj.map_id _) _)⟩
  have e : M.obj.map (𝟙 q : q ⟶ q).op ((ℓ : R) ^ q.level • s) = (ℓ : R) ^ q.level • s :=
    congr($(M.obj.map_id _) _)
  rwa [e] at h

/-- On sections near a point, a map of schemes of levels `i ≤ j` is surjective. -/
theorem exists_map_chartMap_eq (hM : ∀ {p q : Chart S F} (f : p ⟶ q), IsReduction ℓ M f) (f : p ⟶ q)
    {j : ℕ} (h : i ≤ j) (T : PrimeSpectrum p.ring) (t : M.obj.obj (op (p.toChart i))) :
    ∃ (p' q' : LisseEtale S F) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q')
      (s : M.obj.obj (op (q'.toChart j))), IsEtale a ∧ IsEtale b ∧
        T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
          M.obj.map (chartMap a (le_refl i)).op t = M.obj.map (chartMap g h).op s := by
  obtain ⟨p', q', a, b, g, s, ha, hb, hT, e, hs⟩ := (hM (chartMap f h) T).1 t
  obtain ⟨p₁, a', e₁, ha', he₁, h₁, hP⟩ := exists_scheme ha
  obtain ⟨q₁, b', e₂, hb', he₂, h₂, -⟩ := exists_scheme hb
  have hg : g.power = 0 := by
    have := congrArg Chart.Hom.power e
    have h₀ : a.power + 0 = g.power + b.power := this
    rw [ha.power_eq, hb.power_eq, add_zero, add_zero] at h₀
    exact h₀.symm
  have he₂' : e₂.inv.power = 0 := by
    have h₀ : e₂.hom.power + e₂.inv.power = 0 := congrArg Chart.Hom.power e₂.hom_inv_id
    rwa [he₂.power_eq, zero_add] at h₀
  have hg' : (e₁.hom ≫ g ≫ e₂.inv).power = 0 := by
    change e₁.hom.power + (g.power + e₂.inv.power) = 0
    rw [he₁.power_eq, hg, he₂', add_zero, add_zero]
  obtain ⟨g', hg'⟩ := exists_chartMap_eq _ hg'
  have h₃ : chartMap g' h ≫ e₂.hom = e₁.hom ≫ g :=
    (Iso.eq_comp_inv e₂).1 (hg'.trans (Category.assoc _ _ _).symm)
  refine ⟨p₁, q₁, a', b', g', M.obj.map e₂.hom.op s, ha', hb', hP hT, ?_, ?_⟩
  · refine chartMap_injective (h := h) ?_
    rw [← chartMap_comp a' f le_rfl h, ← chartMap_comp g' b' h le_rfl, ← h₁, ← h₂, Category.assoc,
      e, reassoc_of% h₃]
  · have e₃ := congr($(M.obj.map_comp a.op e₁.hom.op) t)
    have e₄ := congr($(M.obj.map_comp g.op e₁.hom.op) s)
    have e₅ := congr($(M.obj.map_comp e₂.hom.op (chartMap g' h).op) s)
    exact (congrArg (fun f ↦ M.obj.map f.op t) h₁.symm).trans (e₃.trans
      ((congrArg (M.obj.map e₁.hom.op) hs).trans (e₄.symm.trans
        ((congrArg (fun f ↦ M.obj.map f.op s) h₃.symm).trans e₅))))

theorem isInverseImage_levelSheaf (hM : ∀ {p q : Chart S F} (f : p ⟶ q), IsReduction ℓ M f)
    (f : p ⟶ q) : Weil.IsInverseImage (levelSheaf M i) f := fun p q _ _ f _ _ _ T ↦ by
  refine ⟨fun t ↦ exists_map_chartMap_eq hM f le_rfl T t, fun s hs ↦ ?_⟩
  obtain ⟨q', b, u, hb, ⟨Q, hQ⟩, h⟩ := ((hM (chartMap f (le_refl i)) T).2 s).1
    ((vanishesAt_levelSheaf_iff _ _).1 hs)
  refine (vanishesAt_levelSheaf_iff _ _).2 ?_
  have hq : q'.level = i := hb.level_eq
  obtain ⟨r, c, hc, ⟨Q', hQ'⟩, h'⟩ := vanishesAt_smul hM u Q
  refine ⟨r, c ≫ b, hc.comp hb,
    ⟨Q', (congrArg (PrimeSpectrum.comap b.algHom.toRingHom) hQ').trans hQ⟩, ?_⟩
  · have e := congr($(M.obj.map_comp b.op c.op) s)
    refine e.trans ((congrArg (M.obj.map c.op) h).trans ?_)
    rw [← hq]
    exact h'

open StatementNotions.WebsterWilliamson in
theorem isColimit_levelSystem (hM : ∀ {p q : Chart S F} (f : p ⟶ q), IsReduction ℓ M f) (m : ℕ) :
    ∃ h : (ℓ ^ m • 𝟙 ((levelSystem M).obj (op (m + 1)))) ≫
      (levelSystem M).map (homOfLE m.le_succ).op = 0,
        Nonempty (IsColimit (CokernelCofork.ofπ _ h)) := by
  let π : levelSheaf M (m + 1) ⟶ levelSheaf M m := (levelSystem M).map (homOfLE m.le_succ).op
  have w : (ℓ ^ m • 𝟙 (levelSheaf M (m + 1))) ≫ π = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
      ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)))
    refine (congrArg (π.hom.app p) (Weil.hom_app_nsmul_id _ _ s)).trans
      (Weil.eq_zero_of_vanishesAt fun P ↦ (vanishesAt_levelSheaf_iff _ _).2 ?_)
    refine ((hM (chartMap (𝟙 p.unop) m.le_succ) P).2 _).2 ⟨_, 𝟙 _, s, .id, ⟨_, rfl⟩, ?_⟩
    refine congr($(M.obj.map_id _) _).trans ?_
    rw [Nat.cast_pow]
    rfl
  have : Epi π := epi_of_locally fun p t ↦ ⟨Presheaf.imageSieve π.hom t, fun P ↦ by
    obtain ⟨p', q', a, b, g, s, ha, -, hP, -, h⟩ := exists_map_chartMap_eq hM (𝟙 p) m.le_succ P t
    refine ⟨p', a, ⟨M.obj.map (chartMap g le_rfl).op s, ?_⟩, ha, hP⟩
    exact (congr($(map_chartMap_comp M (𝟙 p') g m.le_succ le_rfl) s)).trans ((congrArg
      (fun g ↦ M.obj.map (chartMap g m.le_succ).op s) (Category.id_comp g)).trans h.symm),
    fun _ _ h ↦ h⟩
  have hE : (ShortComplex.mk _ _ w).Exact := exact_of_locally _ fun p s hs ↦
    ⟨Presheaf.imageSieve (ℓ ^ m • 𝟙 (levelSheaf M (m + 1))).hom s, fun P ↦ by
      have h₀ : VanishesAt M (M.obj.map (chartMap (𝟙 p) m.le_succ).op s) P :=
        ⟨_, 𝟙 _, .id, ⟨P, rfl⟩, (congrArg (M.obj.map _) hs).trans (map_zero _)⟩
      obtain ⟨q', b, u, hb, hP, h⟩ := ((hM (chartMap (𝟙 p) m.le_succ) P).2 s).1 h₀
      obtain ⟨q₁, b', e, hb', -, he, hP'⟩ := exists_scheme hb
      refine ⟨q₁, b', ⟨M.obj.map e.hom.op u, ?_⟩, hb', hP' hP⟩
      refine (Weil.hom_app_nsmul_id (levelSheaf M (m + 1)) _ _).trans ?_
      rw [Nat.cast_pow]
      refine ((M.obj.map e.hom.op).hom.map_smul _ u).symm.trans ((congrArg (M.obj.map e.hom.op)
        h.symm).trans ?_)
      exact congr($(M.obj.map_comp b.op e.hom.op) s).symm.trans
        (congrArg (fun f ↦ M.obj.map f.op s) he),
    fun _ _ h ↦ h⟩
  exact ⟨w, ⟨hE.gIsCokernel⟩⟩

theorem isConstructible_levelSystem (hM : IsChartConstructible ℓ M) :
    Weil.IsConstructible ℓ (levelSystem M) := fun m ↦ by
  refine ⟨fun p Z hZ hZ' ↦ ?_, fun f ↦ isInverseImage_levelSheaf hM.2 f,
    isColimit_levelSystem hM.2 m⟩
  obtain ⟨U, hU, hU', h⟩ := hM.1 (p.toChart m) Z hZ hZ'
  exact ⟨U, hU, hU', isLocallyConstantOn_levelSheaf h⟩

end WebsterWilliamson
