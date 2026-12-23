import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Constructible

/-!
# Sheaves that are compatible with inverse images

A map between two geometric points of a quotient stack gives a map between the stalks of a sheaf.
The sheaf is compatible with inverse images, if and only if all these maps are isomorphisms.

## Main definitions

* `WebsterWilliamson.IsCartesian`: the sheaves that are compatible with inverse images.

## Main results

* `WebsterWilliamson.IsCartesian.isIso`, `WebsterWilliamson.isCartesian_of_isIso`: the criterion for
  the stalks.
* The middle sheaf of an exact sequence of five sheaves is compatible with inverse images, if the
  others are.
-/

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale QuotientStack.GeometricPoint GrothendieckTopology.Point

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {P Q : GeometricPoint S F}

variable (π : P.toPoint ⟶ Q.toPoint) {R : Type} [CommRing R]

/-- The image of a germ under a map between geometric points. -/
theorem sheafFiber_germ (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) {V : Over P}
    {W : Over Q} {g : V.left.scheme ⟶ W.left.scheme}
    (hg : π.hom.app _ (mapGerm W (𝟙 _)) = mapGerm V g) (s : K.obj.obj (op W.left.scheme)) :
    π.sheafFiber.app K (germ K W.hom s) = germ K V.hom (K.obj.map g.op s) := by
  have h := toPresheafFiber_comp_presheafFiber π K.obj (mapGerm W (𝟙 _))
  rw [hg, ← Category.id_comp g, ← map_mapGerm, ← toPresheafFiber_w] at h
  exact congr($h s)

variable (S F R) in
/-- The sheaves that are compatible with inverse images. -/
def IsCartesian : ObjectProperty (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) := fun K ↦
  ∀ ⦃p q : LisseEtale S F⦄ (f : p ⟶ q), Weil.IsInverseImage K f

variable {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- If a sheaf is compatible with inverse images, then the maps between geometric points give
isomorphisms of its stalks. -/
theorem IsCartesian.isIso (hK : IsCartesian S F R K) : IsIso (π.sheafFiber.app K) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun x ↦ ?_⟩
  · refine (injective_iff_map_eq_zero (π.sheafFiber.app K).hom).2 fun x hx ↦ ?_
    obtain ⟨W, f, s, rfl⟩ := exists_germ_eq x
    obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm (Over.mk f) (𝟙 _)))
    have h := ((hK g).sections V.left.prime).2 s
      ((germ_eq_zero_iff K V.hom _).1 ((sheafFiber_germ π K hg.symm s).symm.trans hx))
    exact (germ_eq_zero_iff K f s).2 ((congrArg (fun z : W.scheme.ring →ₐ[k] F ↦
      Weil.VanishesAt K s ((⊥ : PrimeSpectrum F).comap z.toRingHom))
        (value_comp_eq_of_hom π hg.symm)).mp h)
  · obtain ⟨V, f, t, rfl⟩ := exists_germ_eq x
    obtain ⟨V₀, g₀, hg₀⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm (Over.mk (𝟙 Q)) (𝟙 _)))
    obtain ⟨V₁, c, d, -⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk f) V₀
    obtain ⟨p', q', a, b, g, s, ha, hb, ⟨T, hT⟩, w, h⟩ :=
      ((hK (d.left.1 ≫ g₀)).sections V₁.left.prime).1 (K.obj.map c.left.1.op t)
    obtain ⟨V₂, e, i, hi, -⟩ := V₁.left.exists_lift (𝟙 _) ha T hT.symm
    have hi : e.1 = i ≫ a := (Category.comp_id _).symm.trans hi
    have w' : (i ≫ g) ≫ b = (e ≫ d.left).1 ≫ g₀ :=
      (Category.assoc ..).trans ((congrArg (i ≫ ·) w.symm).trans ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ d.left.1 ≫ g₀) hi.symm).trans (Category.assoc ..).symm)))
    let W : GeometricPoint S F := ⟨q', V₂.value.comp (i ≫ g).algHom, by
      rw [AlgHom.comp_assoc, (i ≫ g).comp_structureMap, V₂.value_comp_structureMap]⟩
    let j : W ⟶ Q := ⟨b, hb, (congrArg (fun h ↦ V₂.value.comp (Hom.algHom h)) w').trans
      ((congrArg (AlgHom.comp · g₀.algHom) (e ≫ d.left).2.2).trans
        (value_comp_eq_of_hom π hg₀.symm))⟩
    refine ⟨germ K j s, (sheafFiber_germ π K (V := Over.mk (e ≫ V₁.hom)) (W := Over.mk j)
      (g := i ≫ g) ?_ s).trans ?_⟩
    · refine hom_app_mapGerm_eq π rfl ((congrArg (mapGerm (Over.mk (e ≫ V₁.hom))) w').trans
        (.trans ?_ hg₀))
      exact mapGerm_comp (V := Over.mk (e ≫ V₁.hom)) (Over.homMk e ≫ d) g₀
    · have h₁ : K.obj.map (i ≫ g).op s = K.obj.map (e ≫ c.left).1.op t := by
        refine congr($(K.obj.map_comp g.op i.op) s).trans ((congrArg (K.obj.map i.op) h.symm).trans
          ?_)
        refine congr($(K.obj.map_comp a.op i.op) _).symm.trans ?_
        rw [← op_comp, ← hi]
        exact congr($(K.obj.map_comp c.left.1.op e.1.op) t).symm
      refine (congrArg (germ K (e ≫ V₁.hom)) h₁).trans ?_
      have h₂ : e ≫ V₁.hom = (e ≫ c.left) ≫ f :=
        ((Category.assoc ..).trans (congrArg (e ≫ ·) (Over.w c))).symm
      rw [h₂, germ_map]

/-- A sheaf is compatible with inverse images, if the maps between geometric points give
isomorphisms of its stalks. -/
theorem isCartesian_of_isIso (hK : ∀ {P Q : GeometricPoint S F} (π : P.toPoint ⟶ Q.toPoint),
    IsIso (π.sheafFiber.app K)) : IsCartesian S F R K :=
  fun _ _ _ p q _ _ f _ _ _ T ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let Q {P : GeometricPoint S F} (g : P.scheme ⟶ p) : GeometricPoint S F :=
    ⟨q, P.value.comp (g ≫ f).algHom, by
      rw [AlgHom.comp_assoc, (g ≫ f).comp_structureMap, P.value_comp_structureMap]⟩
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨P, g, hg, -, hT⟩ := exists_point isOpen_univ (Set.mem_univ T)
    obtain ⟨π, hπ⟩ := exists_hom (Q := Q g) (g ≫ f) rfl
    obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (hK π)).2
      (germ K (𝟙 P) (K.obj.map g.op t))
    obtain ⟨W, j, s, rfl⟩ := exists_germ_eq y
    obtain ⟨V, h, w, hh⟩ := hπ (Over.mk j)
    have h₁ := (sheafFiber_germ π K hh s).symm.trans (hy.trans (germ_map K V.hom (𝟙 P) _).symm)
    rw [Category.comp_id, ← sub_eq_zero, ← map_sub, germ_eq_zero_iff] at h₁
    obtain ⟨p', a, ha, hP, h₁⟩ := h₁
    have hb : IsEtale (a ≫ V.hom.1 ≫ g) := ha.comp (V.hom.2.1.comp hg)
    refine ⟨p', W.scheme, a ≫ V.hom.1 ≫ g, j.1, a ≫ h, s, hb, j.2.1, ?_, ?_, ?_⟩
    · refine ((PrimeSpectrum.le_iff_specializes _ _).1 hT).mem_open
        (Weil.isOpenMap_spectrumMap hb).isOpen_range ?_
      obtain ⟨T', hT'⟩ := hP
      exact ⟨T', (congrArg (Weil.spectrumMap (V.hom.1 ≫ g)) hT').trans (spectrumMap_prime V.hom g)⟩
    · exact (Category.assoc ..).trans ((congrArg (a ≫ ·) ((Category.assoc ..).trans w)).trans
        (Category.assoc ..).symm)
    · rw [map_sub, sub_eq_zero] at h₁
      refine congr($(K.obj.map_comp (V.hom.1 ≫ g).op a.op) t).trans ?_
      refine (congrArg (K.obj.map a.op) congr($(K.obj.map_comp g.op V.hom.1.op) t)).trans ?_
      exact h₁.symm.trans congr($(K.obj.map_comp h.op a.op) s).symm
  · obtain ⟨P, g, hg, hP, hT⟩ := exists_point (isOpen_setOf_vanishesAt _) hs
    obtain ⟨π, hπ⟩ := exists_hom (Q := Q g) (g ≫ f) rfl
    obtain ⟨V, h, w, hh⟩ := hπ (Over.mk (𝟙 _))
    have h₁ : K.obj.map h.op s = K.obj.map (V.hom.1 ≫ g).op (K.obj.map f.op s) :=
      (congrArg (fun h ↦ K.obj.map h.op s) ((Category.comp_id h).symm.trans
        (w.symm.trans (Category.assoc ..).symm))).trans congr($(K.obj.map_comp ..) s)
    have h₂ : germ K V.hom (K.obj.map h.op s) = 0 := (germ_eq_zero_iff ..).2 (h₁ ▸
      Weil.vanishesAt_map (V.hom.1 ≫ g)
        ((congrArg (Weil.VanishesAt K _) (spectrumMap_prime V.hom g)).mpr hP))
    have h₃ := (germ_eq_zero_iff K (𝟙 (Q g)) s).1 (((ConcreteCategory.isIso_iff_bijective _).1
      (hK π)).1 ((sheafFiber_germ π K hh s).trans (h₂.trans (map_zero _).symm)))
    exact (((PrimeSpectrum.le_iff_specializes _ _).1 hT).map
      (Weil.spectrumMap f).continuous).mem_open (isOpen_setOf_vanishesAt s) h₃

instance : (IsCartesian S F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, isCartesian_of_isIso fun {P Q} _ ↦
    ⟨0, (Q.toPoint.sheafFiber.map_isZero (isZero_zero _)).eq_of_src _ _,
      (P.toPoint.sheafFiber.map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩

open ComposableArrows in
/-- **The five lemma** for sheaves that are compatible with inverse images. -/
instance : IsClosedUnderExact (IsCartesian S F R) where
  prop_of_exact {K₁ K₂ K₃ K₄ K₅ f₁ f₂ f₃ f₄} _ _ _ e₁ e₂ e₃ h₁ h₂ h₄ h₅ :=
    isCartesian_of_isIso fun {P Q} π ↦ by
    let X := mk₄ f₁ f₂ f₃ f₄
    have hX : X.Exact := exact_of_δ₀ e₁.exact_toComposableArrows
      (exact_of_δ₀ e₂.exact_toComposableArrows e₃.exact_toComposableArrows)
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hX.comp Q.toPoint.sheafFiber)
      (hX.comp P.toPoint.sheafFiber) (Functor.whiskerLeft X π.sheafFiber) (h₁.isIso π).epi_of_iso
        (h₂.isIso π) (h₄.isIso π) (h₅.isIso π).mono_of_iso

end WebsterWilliamson
