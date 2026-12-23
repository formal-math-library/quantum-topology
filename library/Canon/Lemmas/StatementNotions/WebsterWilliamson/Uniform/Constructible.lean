import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Links
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Systems

/-!
# Constructible `ℓ`-adic sheaves are uniform
-/

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

/-- If the `m`-th object of a projective system is the quotient by `ℓ ^ m` of the next one, then the
kernel of the transition map is the image of the first object. -/
theorem exists_exact_of_isColimit {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A}
    (h : ∀ m : ℕ, ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ _ w))) :
    ∃ μ : ∀ m : ℕ, H.obj (op 1) ⟶ H.obj (op (m + 1)), (∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j) ∧
      ∀ m, ∃ w : μ m ≫ H.map (homOfLE m.le_succ).op = 0, (ShortComplex.mk _ _ w).Exact := by
  choose w hw using h
  have hπ (m : ℕ) : Epi (H.map (homOfLE m.le_succ).op) := epi_of_isColimit_cofork (hw m).some
  have h₀ (m : ℕ) : ℓ ^ m • 𝟙 (H.obj (op m)) = 0 := by
    rw [← cancel_epi (H.map (homOfLE m.le_succ).op), Preadditive.comp_nsmul, Category.comp_id,
      comp_zero, ← w m, Preadditive.nsmul_comp, Category.id_comp]
  have hν (m : ℕ) : (ℓ ^ (m + 1) • 𝟙 _) ≫ (ℓ • 𝟙 (H.obj (op (m + 2)))) = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_succ, h₀]
  let ν (m : ℕ) := (CokernelCofork.IsColimit.desc' (hw (m + 1)).some _ (hν m)).1
  have hν' (m : ℕ) : H.map (homOfLE (m + 1).le_succ).op ≫ ν m = ℓ • 𝟙 _ :=
    (CokernelCofork.IsColimit.desc' (hw (m + 1)).some _ (hν m)).2
  let μ (m : ℕ) : H.obj (op 1) ⟶ H.obj (op (m + 1)) := m.rec (𝟙 _) fun m μ ↦ μ ≫ ν m
  have hμ (m : ℕ) : Epi (H.map (homOfLE m.succ_pos).op) ∧
      H.map (homOfLE m.succ_pos).op ≫ μ m = ℓ ^ m • 𝟙 _ := by
    induction m with
    | zero =>
      have h : H.map (homOfLE Nat.zero.succ_pos).op = 𝟙 _ := H.map_id _
      rw [h]
      exact ⟨inferInstance, by simp [μ]⟩
    | succ m hm =>
      have h : H.map (homOfLE (m + 1).succ_pos).op =
        H.map (homOfLE (m + 1).le_succ).op ≫ H.map (homOfLE m.succ_pos).op := by
          rw [← H.map_comp]
          rfl
      rw [h]
      have := hm.1
      refine ⟨inferInstance, ?_⟩
      change _ ≫ μ m ≫ ν m = _
      rw [Category.assoc, reassoc_of% hm.2, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, hν', smul_smul, pow_succ]
  refine ⟨μ, fun i j hij ↦ ?_, fun m ↦ ?_⟩
  · induction j, hij using Nat.le_induction with
    | base => exact ⟨𝟙 _, Category.comp_id _⟩
    | succ j _ h => exact ⟨h.choose ≫ ν j, by rw [← Category.assoc, h.choose_spec]⟩
  · have := (hμ m).1
    have w' : μ m ≫ H.map (homOfLE m.le_succ).op = 0 := by
      rw [← cancel_epi (H.map (homOfLE m.succ_pos).op), ← Category.assoc, (hμ m).2, w, comp_zero]
    refine ⟨w', ?_⟩
    let φ : ShortComplex.mk _ _ (w m) ⟶ ShortComplex.mk _ _ w' :=
      ⟨H.map (homOfLE m.succ_pos).op, 𝟙 _, 𝟙 _, by simp [(hμ m).2], by simp⟩
    have : Epi φ.τ₁ := this
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      (ShortComplex.exact_of_g_is_cokernel _ (hw m).some)

theorem nonempty_inter_iInter {X ι : Type*} [TopologicalSpace X] [Finite ι] {Z : Set X}
    (hZ : IsIrreducible Z) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hU' : ∀ i, (Z ∩ U i).Nonempty) : (Z ∩ ⋂ i, U i).Nonempty := by
  classical
  let := Fintype.ofFinite ι
  simpa using isIrreducible_iff_sInter.1 hZ (Finset.univ.image U)
    (Finset.forall_mem_image.2 fun j _ ↦ hU j) (Finset.forall_mem_image.2 fun j _ ↦ hU' j)

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p q : LisseEtale S F}

omit [IsAlgClosure k F] in
theorem spectrumMap_prime {P Q : GeometricPoint S F} (a : Q ⟶ P) (f : P.scheme ⟶ p) :
    Weil.spectrumMap (a.1 ≫ f) Q.prime = Weil.spectrumMap f P.prime :=
  congrArg (Weil.spectrumMap f) (GeometricPoint.comap_prime a)

/-- The sections that represent the sections near a subset represent the stalks. -/
theorem bijective_germ_map (hK : ∀ {p q : LisseEtale S F} (f : p ⟶ q), Weil.IsInverseImage K f)
    {h : q ⟶ p} {D : Set (PrimeSpectrum p.ring)} {V : Submodule R (K.obj.obj (op q))}
    (hV : ∀ (r : LisseEtale S F) (g : r ⟶ q), IsEtale g → ∀ (t : K.obj.obj (op r))
      (T : PrimeSpectrum r.ring), T.comap (g ≫ h).algHom.toRingHom ∈ D →
        ∃! v : V, Weil.VanishesAt K (t - K.obj.map g.op v) T)
    {P Q : GeometricPoint S F} (a : Q ⟶ P) (g : Q.scheme ⟶ q)
    (hg : Q.prime.comap (g ≫ h).algHom.toRingHom ∈ D) :
    Function.Bijective fun v : V ↦ germ K a (K.obj.map g.op v) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine ⟨fun v v' hv ↦ ?_, fun x ↦ ?_⟩
  · have h₁ : germ K a (K.obj.map g.op (v.1 - v'.1)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.2 hv
    have h₂ := ((hK g).sections Q.prime).2 _ ((germ_eq_zero_iff K a _).1 h₁)
    refine (hV q (𝟙 q) .id v.1 (Q.prime.comap g.algHom.toRingHom)
      (by rw [Category.id_comp]; exact hg)).unique ?_ ?_
    · exact ⟨q, 𝟙 q, .id, ⟨Q.prime.comap g.algHom.toRingHom, rfl⟩, by simp⟩
    · simpa using h₂
  · obtain ⟨Q₁, f, s, rfl⟩ := exists_germ_eq x
    obtain ⟨W, b, c, hbc⟩ : ∃ (W : GeometricPoint S F) (b : W ⟶ Q) (c : W ⟶ Q₁), b ≫ a = c ≫ f :=
      have ⟨_, b, c, _⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a) (Over.mk f)
      ⟨_, b.left, c.left, (Over.w b).trans (Over.w c).symm⟩
    obtain ⟨p', q', a', b', g', t, ha', hb', ⟨T, hT⟩, e, h₁⟩ :=
      ((hK (b.1 ≫ g)).sections W.prime).1 (K.obj.map c.1.op s)
    have h₂ : T.comap (g' ≫ b').algHom.toRingHom = Q.prime.comap g.algHom.toRingHom := by
      rw [← e, ← GeometricPoint.comap_prime b, ← hT]
      rfl
    obtain ⟨v, hv, -⟩ := hV q' b' hb' t (T.comap g'.algHom.toRingHom)
      (Eq.subst (motive := (· ∈ D)) (congrArg (PrimeSpectrum.comap h.algHom.toRingHom) h₂).symm hg)
    refine ⟨v, ?_⟩
    have h₃ : K.obj.map g'.op (t - K.obj.map b'.op v) =
        K.obj.map a'.op (K.obj.map c.1.op s - K.obj.map b.1.op (K.obj.map g.op v)) := by
      rw [map_sub, map_sub, h₁]
      simp only [← ConcreteCategory.comp_apply, ← K.obj.map_comp, ← op_comp, e]
    have h₄ := (germ_eq_zero_iff K (b ≫ a) _).2
      (hT ▸ Weil.vanishesAt_of_map ha' (h₃ ▸ Weil.vanishesAt_map g' hv))
    rw [map_sub, germ_map, hbc, germ_map, sub_eq_zero] at h₄
    exact h₄.symm

theorem Weil.IsLocallyConstantOn.isConstantOver
    (hK : ∀ {p q : LisseEtale S F} (f : p ⟶ q), Weil.IsInverseImage K f)
    {D : Set (PrimeSpectrum p.ring)} (h : Weil.IsLocallyConstantOn K D) : IsConstantOver D K :=
  fun P f hf hf' ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨q, h, hh, ⟨T, hT⟩, V, hV, hV'⟩ := h _ hf'
  obtain ⟨Q, a, g, hag, -⟩ := P.exists_lift f hh T hT.symm
  have hg : Weil.spectrumMap (g ≫ h) Q.prime ∈ D := by rwa [← hag, spectrumMap_prime]
  let φ : ModuleCat.of R V ⟶ K.obj.obj (op Q.scheme) :=
    ModuleCat.ofHom ((K.obj.map g.op).hom ∘ₗ V.subtype)
  have : IsIso (φ ≫ germ K a) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_germ_map hK hV' a g hg)
  refine ⟨.of_surjective _ (bijective_germ_map hK hV' a g hg).2, Q, a, inv (φ ≫ germ K a) ≫ φ,
    by simp, fun P' g' hg' ↦ ?_⟩
  rw [hag, ← Category.assoc] at hg'
  have h₁ : (φ ≫ (valueTrans g').app K : _ → _) =
      fun v ↦ germ K (𝟙 P') (K.obj.map (g' ≫ g).op v.1) :=
    funext fun v ↦ congrArg (germ K (𝟙 P')) congr($(K.obj.map_comp g.op g'.op) v.1).symm
  have : IsIso (φ ≫ (valueTrans g').app K) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (h₁ ▸ bijective_germ_map hK hV' (𝟙 P') (g' ≫ g) hg')
  rw [Category.assoc]
  infer_instance

omit [IsAlgClosure k F] in
theorem isOpen_setOf_vanishesAt (s : K.obj.obj (op p)) : IsOpen {T | Weil.VanishesAt K s T} := by
  refine isOpen_iff_forall_mem_open.2 fun T ⟨q, f, hf, hT, hs⟩ ↦
    ⟨Set.range (Weil.spectrumMap f), ?_, (Weil.isOpenMap_spectrumMap hf).isOpen_range, hT⟩
  rintro _ ⟨T', rfl⟩
  exact ⟨q, f, hf, ⟨T', rfl⟩, hs⟩

/-- An increasing sequence of kernels of maps from a sheaf that is constant over a subset `D` is
constant over a nonempty open subset of `D`. -/
theorem IsConstantOver.exists_kernel_eq {D : Set (PrimeSpectrum p.ring)} (hK : IsConstantOver D K)
    {P₀ : GeometricPoint S F} {f₀ : P₀.scheme ⟶ p} (hf₀ : IsEtale f₀)
    (hf₀' : Weil.spectrumMap f₀ P₀.prime ∈ D)
    {L : ℕ → Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hL : ∀ j {p q : LisseEtale S F} (f : p ⟶ q), Weil.IsInverseImage (L j) f) (μ : ∀ j, K ⟶ L j)
    (hμ : ∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j) :
    ∃ U, IsOpen U ∧ (D ∩ U).Nonempty ∧ ∃ i, ∀ j ≥ i, ∀ (P : GeometricPoint S F)
      (f : P.scheme ⟶ p), Weil.spectrumMap f P.prime ∈ D ∩ U →
        ∀ x, P.toPoint.sheafFiber.map (μ j) x = 0 → P.toPoint.sheafFiber.map (μ i) x = 0 := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨h₀, Q, a, σ, hσ, h'⟩ := hK P₀ f₀ hf₀ hf₀'
  have := isNoetherian_of_finite R (P₀.toPoint.sheafFiber.obj K : ModuleCat.{0} R)
  let N j T := (Weil.vanishing (L j) T).comap (σ ≫ (μ j).hom.app (op Q.scheme)).hom
  let h := a.1 ≫ f₀
  have hh : IsEtale h := a.2.1.comp hf₀
  have hh' : Weil.spectrumMap h Q.prime ∈ D := by rwa [spectrumMap_prime]
  obtain ⟨_, ⟨⟨i, T⟩, hT, rfl⟩, hN⟩ := set_has_maximal_iff_noetherian.2 this
    ((fun x : ℕ × PrimeSpectrum Q.scheme.ring ↦ N x.1 x.2) '' {x | Weil.spectrumMap h x.2 ∈ D})
    ⟨_, ⟨0, Q.prime⟩, hh', rfl⟩
  have hV : IsOpen {T' | N i T ≤ N i T'} := by
    have : {T' | N i T ≤ N i T'} = ⋂ x ∈ (N i T : Set _),
      {T' | Weil.VanishesAt (L i) ((μ i).hom.app (op Q.scheme) (σ x)) T'} := by
      ext
      simp only [Set.mem_iInter]
      rfl
    rw [this]
    exact (Set.toFinite _).isOpen_biInter fun x _ ↦ isOpen_setOf_vanishesAt _
  refine ⟨_, Weil.isOpenMap_spectrumMap hh _ hV, ⟨_, hT, T, le_refl (N i T), rfl⟩, i,
    fun j hj P f ⟨hP, T', hT', e⟩ x hx ↦ ?_⟩
  obtain ⟨Q₁, g, s, rfl⟩ := exists_germ_eq x
  obtain ⟨Q₂, c, b, hb, hb'⟩ :=
    Q₁.exists_lift (g.1 ≫ f) hh T' ((spectrumMap_prime g f).trans e.symm)
  have e' : Weil.spectrumMap (b ≫ h) Q₂.prime = Weil.spectrumMap f P.prime := by
    rw [← hb, spectrumMap_prime, spectrumMap_prime]
  obtain rfl : T' = Weil.spectrumMap b Q₂.prime := by
    let : Algebra p.ring Q.scheme.ring := h.algHom.toRingHom.toAlgebra
    have : Algebra.Etale p.ring Q.scheme.ring := hh
    exact PrimeSpectrum.ext (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := p.ring) _ _ hb'
      (congrArg PrimeSpectrum.asIdeal (e.trans e'.symm)))
  have hP' : Weil.spectrumMap (b ≫ h) Q₂.prime ∈ D := by rwa [e']
  have := h' Q₂ b hP'
  obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2
    (germ K (𝟙 Q₂) (K.obj.map c.1.op s))
  have key (j) : P.toPoint.sheafFiber.map (μ j) (germ K g s) = 0 ↔
      y ∈ N j (Weil.spectrumMap b Q₂.prime) := by
    have h₁ {q} (b : Q₂.scheme ⟶ q) (t : K.obj.obj (op q)) :
        germ (L j) (𝟙 Q₂) ((L j).obj.map b.op ((μ j).hom.app _ t)) =
          Q₂.toPoint.sheafFiber.map (μ j) (germ K (𝟙 Q₂) (K.obj.map b.op t)) :=
      (congrArg (germ (L j) (𝟙 Q₂)) congr($((μ j).hom.naturality b.op) t).symm).trans (germ_app ..)
    rw [← germ_app, ← germ_map _ c, germ_eq_zero_iff, ← germ_eq_zero_iff _ (𝟙 Q₂), h₁, ← hy]
    refine (h₁ b (σ y)).congr_left.symm.trans ((germ_eq_zero_iff ..).trans
      ⟨((hL j b).sections _).2 _, Weil.vanishesAt_map b⟩)
  rw [key] at hx ⊢
  obtain ⟨ν, hν⟩ := hμ i j hj
  have hj' : N i (Weil.spectrumMap b Q₂.prime) ≤ N j (Weil.spectrumMap b Q₂.prime) := fun y h ↦ by
    have h₁ := h.app ν
    change Weil.VanishesAt (L j) ((μ j).hom.app _ (σ y)) _
    rw [← hν]
    exact h₁
  have h₂ := eq_of_le_of_not_lt (hT'.trans hj') (hN _ ⟨(j, Weil.spectrumMap b Q₂.prime), hP', rfl⟩)
  exact hT' (h₂.symm.subst (motive := (y ∈ ·)) hx)

/-- Constructible `ℓ`-adic sheaves are uniform. -/
theorem isUniform_of_isConstructible [IsNoetherianRing R] {ℓ : ℕ}
    {H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hH : Weil.IsConstructible ℓ H) :
    IsUniform H := fun p Z hZ hZ' ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨μ, hμ, hμ'⟩ := exists_exact_of_isColimit fun m ↦ (hH m).2.2
  choose U hU hU' hc using fun m ↦ (hH m).1 p Z hZ hZ'
  replace hc m := (hc m).isConstantOver (hH m).2.1
  obtain ⟨T, hT, hT'⟩ := hU' 1
  obtain ⟨P, f, hf, hP, hP'⟩ := exists_point (hU 1) hT'
  obtain ⟨V, hV, hV', i, hi⟩ := (hc 1).exists_kernel_eq hf ⟨hZ.stableUnderSpecialization
    ((PrimeSpectrum.le_iff_specializes _ _).1 hP') hT, hP⟩ (fun j ↦ (hH (j + 1)).2.1) μ hμ
  let W := V ∩ ⋂ m : Fin (i + 2), U m
  have hW {m} (hm : m ≤ i + 1) : Z ∩ W ⊆ Z ∩ U m := Set.inter_subset_inter_right _
    (Set.inter_subset_right.trans (Set.iInter_subset (fun m : Fin (i + 2) ↦ U m) ⟨m, by lia⟩))
  refine ⟨W, hV.inter (isOpen_iInter_of_finite fun m ↦ hU m), hZ'.2 _ _ hV
    (isOpen_iInter_of_finite fun m ↦ hU m) (hV'.mono (by grind))
      (nonempty_inter_iInter hZ' (fun m ↦ hU m) fun m ↦ hU' m), ?_⟩
  have hK (m) (hm : i ≤ m) : IsConstantOver (Z ∩ W) (kernel (μ m)) := by
    obtain ⟨ν, hν⟩ := hμ i m hm
    let φ : kernel (μ i) ⟶ kernel (μ m) := kernel.map _ _ (𝟙 _) ν (by rw [hν, Category.id_comp])
    have hφ : φ ≫ kernel.ι (μ m) = kernel.ι (μ i) := by simp [φ]
    have e := ShortComplex.exact_kernel (μ i)
    refine IsConstantOver.of_isIso (prop_of_mono e inferInstance ((hc 1).mono (hW (by lia)))
      ((hc (i + 1)).mono (hW le_rfl))) φ fun P f hf ↦ ?_
    let Φ : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤ _ := P.toPoint.sheafFiber
    have : Mono φ := mono_of_mono_fac hφ
    have hι : Function.Injective (Φ.map (kernel.ι (μ m))) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have : Epi (Φ.map φ) := (ModuleCat.epi_iff_surjective _).2 fun x ↦ by
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (e.map Φ) (Φ.map (kernel.ι (μ m)) x)
        (hi m hm P f ⟨hW (by lia) hf, hf.2.1⟩ _
          congr($(((ShortComplex.mk _ _ (kernel.condition (μ m))).map Φ).zero) x))
      exact ⟨y, hι ((congr($(Φ.map_comp φ _) y).symm.trans congr(Φ.map $hφ y)).trans hy)⟩
    exact isIso_of_mono_of_epi (Φ.map φ)
  rintro ⟨m⟩
  induction m with
  | zero => exact (hc 0).mono (hW (by lia))
  | succ m h =>
    by_cases hm : m ≤ i
    · exact (hc (m + 1)).mono (hW (by lia))
    · obtain ⟨w, hw⟩ := hμ' m
      obtain ⟨O, -, hO⟩ :=
        (IsConstantOver (S := S) (F := F) (R := R) (Z ∩ W)).exists_prop_of_containsZero
      exact IsClosedUnderExact.prop_of_exact (f₄ := (0 : _ ⟶ O)) (w₃ := comp_zero)
        (ShortComplex.exact_kernel (μ m)) hw ((ShortComplex.exact_iff_epi _ rfl).2
          (epi_of_isColimit_cofork (hH m).2.2.choose_spec.some)) (hK m (by lia))
            ((hc 1).mono (hW (by lia))) h hO

end WebsterWilliamson
