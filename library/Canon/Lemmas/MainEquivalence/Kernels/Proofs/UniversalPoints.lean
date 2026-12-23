import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts

/-!
# Universal points of families with parameters

Let `a` take points of a product `T × Z` to points of a prestack `Q`, where `Z` has an initial
point.  The first component and `a` together map `T × Z` to `T × Q`.  Suppose that the values of `a`
at products with the initial point have coproducts with all points of `Q`, and that these are smooth
over the products of algebras.  Then each point of `T × Q` has a universal map to the image of a
point of `T × Z`, and this map is smooth.

## Main results

* `SatakeTheory.MainEquivalence.exists_smooth_universal`.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct DerivedGeometry
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- The map of algebras of the image of a map of points. -/
theorem map_p_eq {W V : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    {x y : W.obj} (f : x ⟶ y) : V.p.map (F.map f) =
      eqToHom (F.w_obj x) ≫ W.p.map f ≫ eqToHom (F.w_obj y).symm :=
  Functor.congr_hom F.w f

/-- The locus where two maps agree, one of which factors through `f`, is smooth over the source of
`f` if the maps are jointly smooth. -/
theorem exists_equalizing {A B C : CommAlgCat.{u} k} (f : A ⟶ C) (g : B ⟶ C) (e : B ⟶ A)
    (h : (Algebra.TensorProduct.productMap f.hom g.hom).toRingHom.Smooth) :
    ∃ (D : CommAlgCat.{u} k) (q : C ⟶ D), g ≫ q = e ≫ f ≫ q ∧ (f ≫ q).hom.toRingHom.Smooth ∧
      ∀ {S : CommAlgCat.{u} k} (s : C ⟶ S), g ≫ s = e ≫ f ≫ s → ∃! t : D ⟶ S, q ≫ t = s := by
  let i : A ⟶ CommAlgCat.of k (A ⊗[k] B) := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : B ⟶ CommAlgCat.of k (A ⊗[k] B) := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let π {S : CommAlgCat.{u} k} (f : A ⟶ S) (g : B ⟶ S) : CommAlgCat.of k (A ⊗[k] B) ⟶ S :=
    CommAlgCat.ofHom (Algebra.TensorProduct.productMap f.hom g.hom)
  have hi {S : CommAlgCat.{u} k} (f : A ⟶ S) (g : B ⟶ S) : i ≫ π f g = f :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
  have hj {S : CommAlgCat.{u} k} (f : A ⟶ S) (g : B ⟶ S) : j ≫ π f g = g :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
  have ext {S : CommAlgCat.{u} k} {s t : CommAlgCat.of k (A ⊗[k] B) ⟶ S} (h : i ≫ s = i ≫ t)
      (h' : j ≫ s = j ≫ t) : s = t :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.ext (congrArg CommAlgCat.Hom.hom h)
      (congrArg CommAlgCat.Hom.hom h'))
  obtain ⟨D, r, q, hpo, -⟩ := exists_pushout (π (𝟙 A) e) (π f g)
  have hr : f ≫ q = r := by
    rw [← hi f g, Category.assoc, ← hpo.w, reassoc_of% hi (𝟙 A) e]
  refine ⟨D, q, ?_, hr ▸ CoarseFunctor.smooth_of_isPushout hpo h, fun {S} s hs => ?_⟩
  · rw [hr, ← hj f g, Category.assoc, ← hpo.w, reassoc_of% hj (𝟙 A) e]
  · have w : π (𝟙 A) e ≫ f ≫ s = π f g ≫ s := ext
      (by rw [reassoc_of% hi (𝟙 A) e, reassoc_of% hi f g])
      (by rw [reassoc_of% hj (𝟙 A) e, reassoc_of% hj f g, hs])
    refine ⟨hpo.desc _ _ w, hpo.inr_desc _ _ _, fun t ht => hpo.hom_ext ?_ ?_⟩
    · rw [hpo.inl_desc, ← hr, Category.assoc, ht]
    · rw [hpo.inr_desc, ht]

variable {T Z Q : ClassicalPrestack k} (a : (T.prod Z).toBasedCategory ⥤ᵇ Q.toBasedCategory)

/-- The values of `a` have the algebras of the first components. -/
theorem obj_fst_eq (P : (T.prod Z).obj) : T.p.obj P.fst = Q.p.obj (a.obj P) :=
  (a.w_obj P).symm

/-- The maps of algebras of values of `a` are those of the first components. -/
theorem map_obj_eq {P P' : (T.prod Z).obj} (f : P ⟶ P') : eqToHom (obj_fst_eq a P) ≫
    Q.p.map (a.map f) = T.p.map f.fst ≫ eqToHom (obj_fst_eq a P') := by
  rw [map_p_eq a f, ← Category.assoc]
  refine (congrArg (· ≫ _) (eqToHom_trans _ _)).trans ?_
  exact Category.id_comp _

/-- The two components of a map to an image have one map of algebras. -/
theorem map_snd_prodLift {x : (T.prod Q).obj} {P : (T.prod Z).obj}
    (f : x ⟶ (prodLift (prodFst T Z) a).obj P) : Q.p.map f.snd =
      eqToHom x.base_eq ≫ T.p.map f.fst ≫ eqToHom (obj_fst_eq a P) := by
  have h := map_snd_eqToHom f
  have e : eqToHom (FiberProductPoint.base_eq ((prodLift (prodFst T Z) a).obj P)) ≫
      eqToHom (obj_fst_eq a P) = 𝟙 _ := eqToHom_trans _ _
  rw [← Category.assoc, ← h, Category.assoc]
  exact ((congrArg (Q.p.map f.snd ≫ ·) e).trans (Category.comp_id _)).symm

/-- **Smooth universal points** of the pair of the first component and a family with parameters. -/
theorem exists_smooth_universal
    {z₀ : Z.obj} (hz : ∀ z, Nonempty (z₀ ⟶ z) ∧ Subsingleton (z₀ ⟶ z))
    (hQ : ∀ (t : T.obj) (P : (T.prod Z).obj) (m : t ⟶ P.fst) (n : z₀ ⟶ P.snd),
      IsProductPoint m n → ∀ E : Q.obj, ∃ (c : Q.obj) (i : a.obj P ⟶ c) (j : E ⟶ c),
        (∀ {y : Q.obj} (f : a.obj P ⟶ y) (g : E ⟶ y), ∃! t : c ⟶ y, i ≫ t = f ∧ j ≫ t = g) ∧
          (Algebra.TensorProduct.productMap
            ((T.p.map m ≫ eqToHom (obj_fst_eq a P)) ≫ Q.p.map i).hom
              (Q.p.map j).hom).toRingHom.Smooth)
    (x : (T.prod Q).obj) :
    ∃ (c : (T.prod Z).obj) (m : x ⟶ (prodLift (prodFst T Z) a).obj c),
      ((T.prod Q).p.map m).hom.toRingHom.Smooth ∧
        ∀ {w : (T.prod Z).obj} (f : x ⟶ (prodLift (prodFst T Z) a).obj w),
          ∃! s : c ⟶ w, m ≫ (prodLift (prodFst T Z) a).map s = f := by
  obtain ⟨P, m₁, n₁, hP⟩ := exists_isProductPoint x.fst z₀
  obtain ⟨c₀, i, j, hu, hs⟩ := hQ _ P m₁ n₁ hP x.snd
  obtain ⟨C, q, hq, hsm, hC⟩ := exists_equalizing _ _ (eqToHom x.base_eq) hs
  obtain ⟨c₁, κ, e, hκ⟩ := Q.exists_lift_iso c₀ q
  obtain ⟨W, v, e₀, hv⟩ := (T.prod Z).exists_lift_iso P (eqToHom (obj_fst_eq a P) ≫ Q.p.map i ≫ q)
  let e' : C ≅ T.p.obj W.fst := e₀
  have hv' : T.p.map v.fst = eqToHom (obj_fst_eq a P) ≫ Q.p.map i ≫ q ≫ e'.hom :=
    hv.trans (by simp only [Category.assoc]; rfl)
  obtain ⟨χ, hχ, hχ'⟩ := Q.exists_factor (i ≫ κ) (a.map v)
    (e.inv ≫ e'.hom ≫ eqToHom (obj_fst_eq a W)) (by
      rw [← cancel_epi (eqToHom (obj_fst_eq a P)), map_obj_eq, hv', Q.p.map_comp, hκ]
      simp)
  have hf : T.p.map (m₁ ≫ v.fst) =
      (((T.p.map m₁ ≫ eqToHom (obj_fst_eq a P)) ≫ Q.p.map i) ≫ q) ≫ e'.hom := by
    rw [T.p.map_comp, hv']
    simp only [Category.assoc]
  have hg : Q.p.map (j ≫ κ ≫ χ) =
      eqToHom x.base_eq ≫ T.p.map (m₁ ≫ v.fst) ≫ eqToHom (obj_fst_eq a W) := by
    rw [Q.p.map_comp, Q.p.map_comp, hκ, hχ, hf]
    have := hq =≫ (e'.hom ≫ eqToHom (obj_fst_eq a W))
    simp only [Category.assoc, e.hom_inv_id_assoc] at this ⊢
    exact this
  obtain ⟨m, -, hm, hm'⟩ := exists_factor_pair (P := x) (z := (prodLift (prodFst T Z) a).obj W)
    (𝟙 x.fst) (𝟙 x.snd) (m₁ ≫ v.fst) (j ≫ κ ≫ χ) (T.p.map (m₁ ≫ v.fst)) (by simp) (by
      refine (congrArg (· ≫ eqToHom (obj_fst_eq a W).symm) hg).trans ?_
      rw [Q.p.map_id, Category.id_comp, Category.assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
      rfl)
  rw [Category.id_comp] at hm hm'
  refine ⟨W, m, ?_, fun {w} f => ?_⟩
  · have h : (T.prod Q).p.map m = T.p.map (m₁ ≫ v.fst) := congrArg T.p.map hm
    rw [h, hf]
    exact hsm.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e').bijective)
  · obtain ⟨b⟩ := (hz w.snd).1
    have := (hz w.snd).2
    let f₁ : x.fst ⟶ w.fst := f.fst
    let f₂ : x.snd ⟶ a.obj w := f.snd
    have hf₂ : Q.p.map f₂ = eqToHom x.base_eq ≫ T.p.map f₁ ≫ eqToHom (obj_fst_eq a w) :=
      map_snd_prodLift a f
    obtain ⟨s₁, ⟨hs₁, -⟩, hs₁'⟩ := hP.existsUnique (z := w) f₁ b
    obtain ⟨u, ⟨hu₁, hu₂⟩, hu₃⟩ := hu (a.map s₁) f₂
    have huα : ((T.p.map m₁ ≫ eqToHom (obj_fst_eq a P)) ≫ Q.p.map i) ≫ Q.p.map u =
        T.p.map f₁ ≫ eqToHom (obj_fst_eq a w) := by
      rw [Category.assoc, ← Q.p.map_comp, hu₁, Category.assoc, map_obj_eq, ← hs₁, T.p.map_comp,
        Category.assoc]
    obtain ⟨d, hd, hd'⟩ := hC (Q.p.map u) (by rw [huα, ← Q.p.map_comp, hu₂, hf₂])
    have hκχ (s : W ⟶ w) : Q.p.map (κ ≫ χ ≫ a.map s) =
        q ≫ e'.hom ≫ T.p.map s.fst ≫ eqToHom (obj_fst_eq a w) := by
      rw [Q.p.map_comp, Q.p.map_comp, hκ, hχ]
      simp only [Category.assoc, e.hom_inv_id_assoc, map_obj_eq]
    have hv₁ (s : W ⟶ w) : i ≫ κ ≫ χ ≫ a.map s = a.map (v ≫ s) := by
      rw [a.map_comp, ← hχ']
      simp only [Category.assoc]
    have h₀ : T.p.map s₁.fst =
        T.p.map v.fst ≫ e'.inv ≫ d ≫ eqToHom (obj_fst_eq a w).symm := by
      rw [hv']
      simp only [Category.assoc, e'.hom_inv_id_assoc]
      rw [reassoc_of% hd, ← Q.p.map_comp_assoc, hu₁, ← Category.assoc, map_obj_eq, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
    obtain ⟨s, hs, hs'⟩ := (T.prod Z).exists_factor v s₁ _ h₀
    have hsd : e'.hom ≫ T.p.map s.fst ≫ eqToHom (obj_fst_eq a w) = d := by
      refine (congrArg (fun r => e'.hom ≫ r ≫ eqToHom (obj_fst_eq a w)) hs).trans ?_
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        e'.hom_inv_id_assoc]
    have hsu : κ ≫ χ ≫ a.map s = u :=
      Q.hom_ext_of_factor i ((hκχ s).trans ((congrArg (q ≫ ·) hsd).trans hd))
        ((hv₁ s).trans ((congrArg a.map hs').trans hu₁.symm))
    refine ⟨s, FiberProductPoint.Hom.ext ?_ ?_, fun s' h' => ?_⟩
    · exact (congrArg (· ≫ s.fst) hm).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun t => m₁ ≫ FiberProductPoint.Hom.fst t) hs').trans hs₁))
    · exact (congrArg (· ≫ a.map s) hm').trans ((Category.assoc _ _ _).trans
        ((congrArg (j ≫ ·) ((Category.assoc _ _ _).trans hsu)).trans hu₂))
    · have h₁ : (m₁ ≫ v.fst) ≫ s'.fst = f₁ :=
        (congrArg (· ≫ s'.fst) hm).symm.trans (congrArg FiberProductPoint.Hom.fst h')
      have h₂ : (j ≫ κ ≫ χ) ≫ a.map s' = f₂ :=
        (congrArg (· ≫ a.map s') hm').symm.trans (congrArg FiberProductPoint.Hom.snd h')
      have h₃ : v ≫ s' = s₁ := hs₁' _ ⟨(Category.assoc _ _ _).symm.trans h₁, Subsingleton.elim _ _⟩
      have h₄ : κ ≫ χ ≫ a.map s' = u := hu₃ _ ⟨(hv₁ s').trans (congrArg a.map h₃), by
        rw [← h₂, Category.assoc, Category.assoc]⟩
      have h₅ : e'.hom ≫ T.p.map s'.fst ≫ eqToHom (obj_fst_eq a w) = d :=
        hd' _ ((hκχ s').symm.trans (congrArg Q.p.map h₄))
      refine (T.prod Z).hom_ext_of_factor v ?_ (h₃.trans hs'.symm)
      exact (cancel_mono (eqToHom (obj_fst_eq a w))).1 ((cancel_epi e'.hom).1 (h₅.trans hsd.symm))

end SatakeTheory.MainEquivalence

end
