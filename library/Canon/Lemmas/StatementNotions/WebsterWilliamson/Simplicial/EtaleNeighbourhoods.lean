import Canon.Lemmas.CategoryTheory.Sites.LocallyFlat
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EtaleLimits

/-!
# Étale neighbourhoods on the simplicial scheme of a quotient stack

Let `[X / G]` be the quotient of a variety by an affine algebraic group. The schemes of the
lisse-étale site with lifts to `X` are the simplices of a Čech nerve. Near every point, such a
simplex lies in an affine scheme that is étale over the simplicial scheme `(G ^ n × X)_n`. The maps
to such schemes are cofiltered. Hence the inverse images of the sheaves on the simplicial scheme are
exact.

## Main results

* `WebsterWilliamson.isEtalePoint_schemePoint`: open parts of a variety are étale.
* `WebsterWilliamson.exists_hom_cechFunctor`: the étale neighbourhoods.
* `WebsterWilliamson.SimplicialEtale.isCofiltered_structuredArrow`
* `WebsterWilliamson.SimplicialEtale.isLocallyFlat_cechFunctor`
-/

open AlgebraicGeometry CategoryTheory Limits Opposite Simplicial TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack SimplicialEtale Supplements.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}

section

variable {X : Over (Spec (.of k))} (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)
  {A : CommAlgCat.{0} k} (j : (algSpec (.of k)).obj (op A) ⟶ X) [IsOpenImmersion j.left]

/-- An affine open part of the space of a quotient stack is étale over the space. -/
theorem isEtalePoint_schemePoint : IsEtalePoint (X := S.space) (A := A) (schemePoint e j) := by
  intro B I hI y f h
  obtain ⟨z, rfl⟩ := (schemePoint e (A := B)).surjective y
  let π := Ideal.Quotient.mkₐ k I
  have h₁ : (algSpec (.of k)).map (CommAlgCat.ofHom f).op ≫ j =
      (algSpec (.of k)).map (CommAlgCat.ofHom π).op ≫ z :=
    (schemePoint e).injective ((mapPoint_schemePoint e f j).symm.trans
      (h.trans (mapPoint_schemePoint e π z)))
  have h₂ : Function.Surjective ((algSpec (.of k)).map (CommAlgCat.ofHom π).op).left := by
    have : I ≤ nilradical B := fun a ha ↦
      ⟨2, Ideal.mem_bot.1 (Eq.subst (motive := (a ^ 2 ∈ ·)) hI (Ideal.pow_mem_pow ha 2))⟩
    exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical this).2
  have h₃ : Set.range z.left ⊆ Set.range j.left := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨p, rfl⟩ := h₂ p
    exact ⟨_, congr(($h₁).left p)⟩
  obtain ⟨f', rfl⟩ := exists_map_comp_eq h₃
  refine ⟨f'.hom, ⟨?_, mapPoint_schemePoint e f'.hom j⟩, fun g hg ↦ ?_⟩
  · have h₄ : f' ≫ CommAlgCat.ofHom π = CommAlgCat.ofHom f := eq_of_map_comp_eq (by
      rw [op_comp, Functor.map_comp, Category.assoc, h₁])
    exact congrArg (·.hom) h₄
  · have h₅ : CommAlgCat.ofHom g = f' := eq_of_map_comp_eq ((schemePoint e).injective
      ((mapPoint_schemePoint e g j).symm.trans hg.2))
    exact congrArg (·.hom) h₅

end

/-- Near every point of an affine scheme, a map to the space of an algebraic quotient stack has its
values in an affine open part. -/
theorem exists_isEtalePoint [S.IsAlgebraic] {B : Type} [CommRing B] [Algebra k B] (y : S.Points B)
    (T : PrimeSpectrum B) : ∃ b ∉ T.asIdeal, ∃ (A : CommAlgCat.{0} k) (x : S.Points A)
      (f : A →ₐ[k] Localization.Away b), Algebra.FiniteType k A ∧ IsEtalePoint (X := S.space) x ∧
        mapPoint f x = mapPoint (IsScalarTower.toAlgHom k B (Localization.Away b)) y := by
  obtain ⟨X, hX, -, -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  obtain ⟨z, rfl⟩ := (schemePoint e (A := .of k B)).surjective y
  let 𝒰 := X.left.affineCover
  let i := 𝒰.idx (z.left T)
  let U : Over (Spec (.of k)) := Over.mk (𝒰.f i ≫ X.hom)
  let u : U ⟶ X := Over.homMk (𝒰.f i)
  obtain ⟨⟨A⟩, ⟨a⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (𝒰.X i)) : IsAffine U.left)
  have : IsIso a.hom.left := inferInstanceAs (IsIso ((Over.forget _).map a.hom))
  have hA : LocallyOfFiniteType ((algSpec (.of k)).obj (op A)).hom := by
    rw [← Over.w a.hom]
    exact inferInstanceAs (LocallyOfFiniteType (a.hom.left ≫ 𝒰.f i ≫ X.hom))
  let j := a.hom ≫ u
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (a.hom.left ≫ 𝒰.f i))
  have hi : z.left T ∈ Set.range j.left := by
    obtain ⟨v, hv⟩ := 𝒰.covers (z.left T)
    obtain ⟨w, rfl⟩ := a.hom.left.surjective v
    exact ⟨w, hv⟩
  obtain ⟨_, ⟨b, rfl⟩, hb, hb'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := T)
      (u := z.left ⁻¹' Set.range j.left) hi
        (j.left.isOpenEmbedding.isOpen_range.preimage z.left.continuous)
  let l := IsScalarTower.toAlgHom k B (Localization.Away b)
  have hl := PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
  obtain ⟨g, hg⟩ := exists_map_comp_eq (A := A) (B := .of k (Localization.Away b)) (j := j)
    (y := (algSpec (.of k)).map (CommAlgCat.ofHom l).op ≫ z) (by
      rintro _ ⟨z, rfl⟩
      exact hb' (hl.le ⟨z, rfl⟩))
  exact ⟨b, hb, A, schemePoint e j, g.hom,
    RingHom.finiteType_algebraMap.1 (HasRingHomProperty.Spec_iff.1 hA),
    isEtalePoint_schemePoint e j, (mapPoint_schemePoint e g.hom j).trans
      ((congrArg (schemePoint e) hg).trans (mapPoint_schemePoint e (A := .of k B) l z).symm)⟩

variable (S) in
/-- Families of points of an affine algebraic group are the points of an affine scheme of finite
type. -/
theorem exists_universal_family [S.IsAlgebraic] (n : ℕ) :
    ∃ (H : CommAlgCat.{0} k) (t : Fin n → S.Group H), Algebra.FiniteType k H ∧
      ∀ (B : CommAlgCat.{0} k) (s : Fin n → S.Group B),
        ∃! f : H →ₐ[k] B, ∀ j, mapGroup f (t j) = s j := by
  induction n with
  | zero =>
    exact ⟨.of k k, finZeroElim, inferInstanceAs (Algebra.FiniteType k k), fun B s ↦
      ⟨Algebra.ofId k B, finZeroElim, fun f _ ↦ Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    obtain ⟨H, t, hH, h⟩ := ih
    obtain ⟨G, hG, ⟨g⟩⟩ := exists_corepresentableBy_group S
    let u : S.Group G := g.homEquiv (𝟙 G)
    have hu {B : CommAlgCat.{0} k} (v : S.Group B) : ∃! a : G →ₐ[k] B, mapGroup a u = v := by
      have e (a : G ⟶ B) : mapGroup a.hom u = g.homEquiv a := (g.homEquiv_eq a).symm
      exact ⟨(g.homEquiv.symm v).hom, (e _).trans (g.homEquiv.apply_symm_apply v), fun a ha ↦
        congrArg CommAlgCat.Hom.hom <| g.homEquiv.eq_symm_apply.2 <|
          (e (CommAlgCat.ofHom a)).symm.trans ha⟩
    let A : CommAlgCat.{0} k := .of k (H ⊗[k] G)
    let i : H →ₐ[k] A := Algebra.TensorProduct.includeLeft
    let j : G →ₐ[k] A := Algebra.TensorProduct.includeRight
    refine ⟨A, Fin.cons (mapGroup j u) fun l ↦ mapGroup i (t l), ?_, fun B s ↦ ?_⟩
    · exact .trans hH (inferInstanceAs (Algebra.FiniteType H (H ⊗[k] G)))
    · obtain ⟨f, hf, hf'⟩ := h B (s ∘ Fin.succ)
      obtain ⟨a, ha, ha'⟩ := hu (s 0)
      let c : A →ₐ[k] B := Algebra.TensorProduct.productMap f a
      have h₁ : c.comp i = f := Algebra.TensorProduct.productMap_left ..
      have h₂ : c.comp j = a := Algebra.TensorProduct.productMap_right ..
      refine ⟨c, fun l ↦ ?_, fun c' hc' ↦ Algebra.TensorProduct.ext ?_ ?_⟩
      · cases l using Fin.cases with
        | zero => rw [Fin.cons_zero, ← mapGroup_comp, h₂, ha]
        | succ l =>
          rw [Fin.cons_succ, ← mapGroup_comp, h₁]
          exact hf l
      · exact (hf' (c'.comp i) fun l ↦ (mapGroup_comp ..).trans (hc' l.succ)).trans h₁.symm
      · exact (ha' (c'.comp j) ((mapGroup_comp ..).trans (hc' 0))).trans h₂.symm

/-- If the first vertex of a simplex of the simplicial scheme lies in a scheme that is étale over
the space, then the simplex lies in a scheme that is étale over the simplicial scheme. -/
theorem exists_etale_simplex [S.IsAlgebraic] {n : SimplexCategory} {A B : CommAlgCat.{0} k}
    {x : S.Points A} (hA : Algebra.FiniteType k A) (hx : IsEtalePoint (X := S.space) x)
    {y : S.Simplex B n} {f : A →ₐ[k] B} (h : mapPoint f x = firstVertex y) :
    ∃ (C : CommAlgCat.{0} k) (z : S.Simplex C n) (g : C →ₐ[k] B), Algebra.FiniteType k C ∧
      IsEtalePoint (X := S.simplicialScheme ⋙ (evaluation _ _).obj (op n)) z ∧
        mapSimplex g z = y := by
  obtain ⟨H, t, hH, ht⟩ := exists_universal_family S n.len
  let C : CommAlgCat.{0} k := .of k (A ⊗[k] H)
  let i : A →ₐ[k] C := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] C := Algebra.TensorProduct.includeRight
  let z : S.Simplex C n := orbitSimplex (mapPoint i x) (Fin.cons 1 fun l ↦ mapGroup j (t l))
  have hz {D : CommAlgCat.{0} k} {y : S.Simplex D n} (g : C →ₐ[k] D) : mapSimplex g z = y ↔
      mapPoint (g.comp i) x = firstVertex y ∧
        ∀ l, mapGroup (g.comp j) (t l) = simplexEdge y l.succ := by
    rw [mapSimplex_orbitSimplex, orbitSimplex_eq_iff]
    refine and_congr ?_ (Fin.forall_fin_succ.trans ?_)
    · rw [Fin.cons_zero, map_one, one_smul, mapPoint_comp]
    · rw [Fin.cons_zero, map_one, simplexEdge_zero, mul_one]
      refine (and_iff_right rfl).trans (forall_congr' fun l ↦ ?_)
      rw [Fin.cons_succ, mul_one, mapGroup_comp]
      exact eq_comm
  have key {D : CommAlgCat.{0} k} (y : S.Simplex D n) {f : A →ₐ[k] D}
      (h : mapPoint f x = firstVertex y) :
      ∃! g : C →ₐ[k] D, g.comp i = f ∧ mapSimplex g z = y := by
    obtain ⟨a, ha, ha'⟩ := ht D fun l ↦ simplexEdge y l.succ
    let c : C →ₐ[k] D := Algebra.TensorProduct.productMap f a
    have h₁ : c.comp i = f := Algebra.TensorProduct.productMap_left ..
    have h₂ : c.comp j = a := Algebra.TensorProduct.productMap_right ..
    exact ⟨c, ⟨h₁, (hz c).2 ⟨congr(mapPoint $h₁ x).trans h, fun l ↦
      congr(mapGroup $h₂ (t l)).trans (ha l)⟩⟩, fun g hg ↦ Algebra.TensorProduct.ext
        (hg.1.trans h₁.symm) ((ha' (g.comp j) ((hz g).1 hg.2).2).trans h₂.symm)⟩
  obtain ⟨g, ⟨-, hg⟩, -⟩ := key y h
  refine ⟨C, z, g, .trans hA (inferInstanceAs (Algebra.FiniteType A (A ⊗[k] H))),
    isEtalePoint_of_existsUnique fun D I hI y f hf ↦ ?_, hg⟩
  let π := Ideal.Quotient.mkₐ k I
  have h' := (hz (D := .of k (D ⧸ I)) f).1 hf
  obtain ⟨f₀, ⟨h₁, h₂⟩, h₃⟩ := hx D I hI (firstVertex y) (f.comp i)
    (h'.1.trans (firstVertex_mapSimplex (B := .of k (D ⧸ I)) y π))
  obtain ⟨g, ⟨h₄, h₅⟩, h₆⟩ := key y h₂
  refine ⟨g, ⟨?_, h₅⟩, fun g' hg' ↦ h₆ g' ⟨h₃ _ ⟨?_, ((hz g').1 hg'.2).1⟩, hg'.2⟩⟩
  · refine (key (D := .of k (D ⧸ I)) _ h'.1).unique ⟨?_, ?_⟩ ⟨rfl, hf⟩
    · rw [AlgHom.comp_assoc, h₄, h₁]
    · exact (mapSimplex_comp (C := .of k (D ⧸ I)) g π z).trans (congrArg _ h₅)
  · rw [← AlgHom.comp_assoc, hg'.1]

/-- Near every point, a simplex of the Čech nerve lies in an affine scheme that is étale over the
simplicial scheme. -/
theorem exists_hom_cechFunctor [S.IsAlgebraic] (P : CechSite S.atlasLifts)
    (T : PrimeSpectrum P.base.ring) : ∃ b ∉ T.asIdeal, ∃ (r : SimplicialEtale S.simplicialScheme)
      (a : P.restrict (P.base.ofEtaleMap (Localization.Away b)) ⟶ (cechFunctor S).obj r),
        IsIso a.face := by
  obtain ⟨b, hb, A, x, f, hA, hx, h⟩ := exists_isEtalePoint (firstVertex (cechSimplex P)) T
  let Q := P.restrict (P.base.ofEtaleMap (Localization.Away b))
  obtain ⟨C, z, g, hC, hz, hg⟩ := exists_etale_simplex (y := cechSimplex Q) hA hx <| h.trans <|
    (mapPoint_smul _ (P.vertex 0) P.base.point).trans (congrArg (· • _) (mul_one _).symm)
  let r : SimplicialEtale S.simplicialScheme := ⟨Q.dim, C, z, hC, hz⟩
  let a : Q ⟶ toCechSite r := homToCechSite (𝟙 Q.dim) g ((faceSimplex_id _).trans hg.symm)
  exact ⟨b, hb, r, a, inferInstanceAs (IsIso (𝟙 Q.dim))⟩

namespace SimplicialEtale

variable [S.IsAlgebraic] {P : CechSite S.atlasLifts} {r : SimplicialEtale S.simplicialScheme}

/-- Two maps from a simplex of the Čech nerve to schemes over the simplicial scheme factor through
one map, if the first stays in the same degree. -/
theorem exists_common_map (a : P ⟶ (cechFunctor S).obj r) [IsIso a.face]
    {p : SimplicialEtale S.simplicialScheme} (b : P ⟶ (cechFunctor S).obj p) :
    ∃ (r' : SimplicialEtale S.simplicialScheme) (a' : P ⟶ (cechFunctor S).obj r') (u : r' ⟶ r)
      (v : r' ⟶ p), IsIso a'.face ∧ a' ≫ (cechFunctor S).map u = a ∧
        a' ≫ (cechFunctor S).map v = b := by
  let a₁ : P ⟶ toCechSite r := a
  let b₁ : P ⟶ toCechSite p := b
  let ψ : r.degree ⟶ P.dim := a₁.face
  let φ : p.degree ⟶ P.dim := b₁.face
  have : IsIso ψ := inferInstanceAs (IsIso a.face)
  let χ : p.degree ⟶ r.degree := φ ≫ inv ψ
  have hχ : χ ≫ ψ = φ := by simp [χ]
  obtain ⟨A, i, j, hA, hi, hij, h⟩ :=
    exists_fibreProduct r (hasClosedEquality_simplicialScheme S) p χ
  obtain ⟨c, hc, hc'⟩ := h P.base.ring a₁.base.algHom b₁.base.algHom <|
    (congrArg (faceSimplex χ) (faceSimplex_cechSimplex a₁).symm).trans <|
      (faceSimplex_comp χ ψ _).symm.trans <|
        congr(faceSimplex $hχ (cechSimplex P)).trans (faceSimplex_cechSimplex b₁)
  let r' := r.restrict i hA hi
  let v : r' ⟶ p := homMk χ j hij
  let a' : P ⟶ toCechSite r' := homToCechSite ψ c <|
    (faceSimplex_cechSimplex a₁).trans <|
      (congrArg (mapSimplex · _) hc.symm).trans (mapSimplex_comp i c _)
  refine ⟨r', a', r.restrictMap i hA hi, v, inferInstanceAs (IsIso ψ),
    hom_toCechSite_ext (Category.id_comp ψ) hc, hom_toCechSite_ext hχ hc'⟩

/-- A map that equalises two maps of schemes over the simplicial scheme comes from their
equaliser. -/
theorem exists_equalising_map (a : P ⟶ (cechFunctor S).obj r) [IsIso a.face]
    {p : SimplicialEtale S.simplicialScheme} {f g : r ⟶ p}
    (h : a ≫ (cechFunctor S).map f = a ≫ (cechFunctor S).map g) :
    ∃ (r' : SimplicialEtale S.simplicialScheme) (a' : P ⟶ (cechFunctor S).obj r') (u : r' ⟶ r),
      a' ≫ (cechFunctor S).map u = a ∧ u ≫ f = u ≫ g := by
  let a₁ : P ⟶ toCechSite r := a
  let ψ : r.degree ⟶ P.dim := a₁.face
  have : IsIso ψ := inferInstanceAs (IsIso a.face)
  have hfg : f.face = g.face := (cancel_mono ψ).1 congr(($h).face)
  obtain ⟨A, i, hA, hi, e, h'⟩ := exists_equaliser hfg
  obtain ⟨c, hc⟩ := h' P.base.ring a₁.base.algHom congr(($h).base.algHom)
  let r' := r.restrict i hA hi
  let a' : P ⟶ toCechSite r' := homToCechSite ψ c <|
    (faceSimplex_cechSimplex a₁).trans <|
      (congrArg (mapSimplex · _) hc.symm).trans (mapSimplex_comp i c _)
  exact ⟨r', a', r.restrictMap i hA hi, hom_toCechSite_ext (Category.id_comp ψ) hc,
    SimplicialEtale.Hom.ext congr($hfg ≫ 𝟙 _) e⟩

/-- The maps from a simplex of the Čech nerve to the schemes over the simplicial scheme are
cofiltered, if there is one in the same degree. -/
theorem isCofiltered_structuredArrow (a : P ⟶ (cechFunctor S).obj r) [IsIso a.face] :
    IsCofiltered (StructuredArrow P (cechFunctor S)) where
  nonempty := ⟨StructuredArrow.mk a⟩
  cone_objs X Y := by
    obtain ⟨r₁, a₁, -, v, _, -, hv⟩ := exists_common_map a X.hom
    obtain ⟨r₂, a₂, u, w, -, hu, hw⟩ := exists_common_map a₁ Y.hom
    exact ⟨StructuredArrow.mk a₂, StructuredArrow.homMk (u ≫ v)
      (by rw [StructuredArrow.mk_hom_eq_self, Functor.map_comp, reassoc_of% hu, hv]),
      StructuredArrow.homMk w hw, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨r₁, a₁, -, v, _, -, hv⟩ := exists_common_map a X.hom
    obtain ⟨r₂, a₂, u, hu, e⟩ := exists_equalising_map a₁ (f := v ≫ f.right) (g := v ≫ g.right) (by
      rw [Functor.map_comp, Functor.map_comp, reassoc_of% hv, reassoc_of% hv, StructuredArrow.w f,
        StructuredArrow.w g])
    exact ⟨StructuredArrow.mk a₂, StructuredArrow.homMk (u ≫ v)
      (by rw [StructuredArrow.mk_hom_eq_self, Functor.map_comp, reassoc_of% hu, hv]),
      StructuredArrow.ext _ _ ((Category.assoc ..).trans (e.trans (Category.assoc ..).symm))⟩

instance isLocallyFlat_cechFunctor :
    (CechSite.topology S.atlasLifts (lisseEtaleTopology S k)).IsLocallyFlat (cechFunctor S) where
  generate_mem P T := by
    obtain ⟨b, hb, r, a, _⟩ := exists_hom_cechFunctor P T
    let u := P.base.ofEtaleMap (Localization.Away b)
    exact ⟨_, u, ⟨_, 𝟙 _, P.restrictMap u, isCofiltered_structuredArrow a, Category.id_comp _⟩,
      P.base.isEtale_ofEtaleMap _,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away b) b).ge hb⟩

end SimplicialEtale

end WebsterWilliamson
