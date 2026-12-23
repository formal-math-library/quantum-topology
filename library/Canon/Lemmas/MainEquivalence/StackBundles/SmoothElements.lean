import Canon.Lemmas.MainEquivalence.StackBundles.Frames
import Canon.Lemmas.MainEquivalence.StackBundles.SplitPairs
import Canon.MainEquivalence.SmoothElements
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Frames and dual pairs are represented by smooth algebras

Over a point of a prestack in groupoids, a vector bundle is a direct summand of a free module.  So
families of vectors with a dual family of linear forms are pairs of matrices, which are represented
by a smooth algebra.  Dual pairs and frames are such families.

## Main results

* `LanglandsStatement.StackBundle.exists_dualFamily`
* `LanglandsStatement.StackBundle.hasSmoothElements_frames`
* `LanglandsStatement.StackBundle.hasSmoothElements_dualPairs`
* `DerivedGeometry.ClassicalPrestack.HasSmoothElements.prod`
-/

universe u

open CategoryTheory DerivedGeometry

noncomputable section

namespace LanglandsStatement.StackBundle

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ} (V : StackBundle X r)

/-- **Coordinates** of a vector bundle at the points under a given point: vectors `w` that span, with
coordinates for which they do, compatible with the maps of points. -/
theorem exists_coordinates (a : X.obj) : ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) (X.p.obj a))
    (w : ∀ {c : X.obj} (_ : a ⟶ c), Fin n → V.module c)
    (s : ∀ {c : X.obj} (_ : a ⟶ c), V.module c →ₗ[X.p.obj c] Fin n → X.p.obj c), e * e = e ∧
      (∀ {c : X.obj} (f : a ⟶ c) x, ∑ i, s f x i • w f i = x) ∧
      (∀ {c : X.obj} (f : a ⟶ c) i j, s f (w f j) i = (X.p.map f).hom (e i j)) ∧
      ∀ {b c : X.obj} (f : a ⟶ b) (g : b ⟶ c) i, V.map g (w f i) = w (f ≫ g) i := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' (X.p.obj a) (V.module a)
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hσ' (x) : π (σ x) = x := LinearMap.congr_fun hσ x
  let e : Matrix (Fin n) (Fin n) (X.p.obj a) := .of fun i j => σ (π (Pi.single j 1)) i
  have hsum (v : Fin n → X.p.obj a) : π v = ∑ i, v i • π (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  choose s hs using fun {c : X.obj} (f : a ⟶ c) => V.exists_linear_extension f
    (P := Fin n → X.p.obj c)
    { toFun x := fun i => (X.p.map f).hom (σ x i)
      map_add' x y := funext fun i => by simp
      map_smul' r x := funext fun i => by simp }
  refine ⟨n, e, fun f i => V.map f (π (Pi.single i 1)), s, ?_, fun {c} f => ?_, fun f i j => ?_,
    fun f g i => (V.map_comp f g _).symm⟩
  · ext i j
    have h := congrFun (congrArg σ ((congrArg π (pi_eq_sum_univ' (σ (π (Pi.single j 1))))).symm.trans
      (hσ' (π (Pi.single j 1))))) i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans h
  · refine fun x => LinearMap.congr_fun (f := (Fintype.linearCombination (X.p.obj c)
      fun i => V.map f (π (Pi.single i 1))).comp (s f)) (g := LinearMap.id)
        (V.linearMap_ext f fun x => ?_) x
    refine (congrArg (Fintype.linearCombination (X.p.obj c) _) (hs f x)).trans ?_
    have h := congrArg (V.map f) ((hsum (σ x)).symm.trans (hσ' x))
    rw [map_sum] at h
    exact (Finset.sum_congr rfl fun i _ => ((V.map f).map_smulₛₗ _ _).symm).trans h
  · exact congrFun (hs f _) i

/-- **The universal family of vectors with a dual family of linear forms** over a point. -/
theorem exists_dualFamily (a : X.obj) (m : ℕ) :
    ∃ (b : X.obj) (g : a ⟶ b) (v : Fin m → V.module b)
      (ξ : Fin m → Module.Dual (X.p.obj b) (V.module b)), (X.p.map g).hom.toRingHom.Smooth ∧
        (∀ i j, ξ i (v j) = (1 : Matrix (Fin m) (Fin m) (X.p.obj b)) i j) ∧
        ∀ {c : X.obj} (f : a ⟶ c) {v' : Fin m → V.module c}
          {ξ' : Fin m → Module.Dual (X.p.obj c) (V.module c)},
          (∀ i j, ξ' i (v' j) = (1 : Matrix (Fin m) (Fin m) (X.p.obj c)) i j) →
          ∃! h : b ⟶ c, g ≫ h = f ∧ (∀ i, V.map h (v i) = v' i) ∧
            ∀ i, V.dualMap h (ξ i) = ξ' i := by
  obtain ⟨n, e, w, s, he, hw, hs, hm⟩ := V.exists_coordinates a
  obtain ⟨b, g, x, y, hg, hxy, hu⟩ := X.exists_isSplit a he m
  have hw' {c : X.obj} (f : a ⟶ c) {ξ ξ' : Module.Dual (X.p.obj c) (V.module c)}
      (h : ∀ i, ξ (w f i) = ξ' (w f i)) : ξ = ξ' := LinearMap.ext fun u => by
    rw [← hw f u, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]
  -- the matrices of a dual family
  have hsplit {c : X.obj} (f : a ⟶ c) {v' : Fin m → V.module c}
      {ξ' : Fin m → Module.Dual (X.p.obj c) (V.module c)}
      (h : ∀ i j, ξ' i (v' j) = (1 : Matrix (Fin m) (Fin m) (X.p.obj c)) i j) :
      IsSplit (e.map (X.p.map f).hom) (.of fun i j => s f (v' j) i)
        (.of fun i j => ξ' i (w f j)) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have h₁ := congrFun (congrArg (s f) (hw f (v' j))) i
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hs] at h₁
      exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans h₁
    · ext i j
      have h₁ := congrArg (ξ' i) (hw f (w f j))
      simp only [map_sum, map_smul, smul_eq_mul, hs] at h₁
      exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans h₁
    · ext i j
      have h₁ := congrArg (ξ' i) (hw f (v' j))
      simp only [map_sum, map_smul, smul_eq_mul] at h₁
      exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans (h₁.trans (h i j))
  let v (j : Fin m) : V.module b := ∑ i, x i j • w g i
  let ξ (i : Fin m) : Module.Dual (X.p.obj b) (V.module b) :=
    ∑ t, y i t • (LinearMap.proj t).comp (s g)
  have hsv {c : X.obj} (h : b ⟶ c) (j i) : s (g ≫ h) (V.map h (v j)) i = (X.p.map h).hom (x i j) := by
    have h₁ := congrFun (congrFun (congrArg (Matrix.map · (X.p.map h).hom) hxy.left) i) j
    refine Eq.trans ?_ h₁
    simp only [v, map_sum, map_smulₛₗ, hm, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Functor.map_comp, Matrix.map_apply, Matrix.mul_apply, map_mul]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hξ (i j) : ξ i (w g j) = y i j := by
    have h₁ := congrFun (congrFun hxy.right i) j
    refine Eq.trans ?_ h₁
    simp [ξ, hs, Matrix.mul_apply]
  refine ⟨b, g, v, ξ, hg, fun i j => ?_, fun {c} f v' ξ' hd => ?_⟩
  · have h₁ := congrFun (congrFun hxy.mul_eq_one i) j
    refine Eq.trans ?_ h₁
    simp only [v, map_sum, map_smul, hξ, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  obtain ⟨h, ⟨rfl, hx, hy⟩, hu'⟩ := hu f (hsplit f hd)
  refine ⟨h, ⟨rfl, fun j => ?_, fun i => hw' (g ≫ h) fun j => ?_⟩, fun t ht => hu' t ⟨ht.1, ?_, ?_⟩⟩
  · refine Eq.trans ?_ (hw (g ≫ h) (v' j))
    simp only [v, map_sum, map_smulₛₗ, hm]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (congrFun (congrFun hx i) j)
  · rw [← hm g h, dualMap_map, hξ, hm]
    exact congrFun (congrFun hy i) j
  · ext i j
    rw [Matrix.map_apply, Matrix.of_apply, ← hsv t, ht.2.1, ht.1]
  · ext i j
    rw [Matrix.map_apply, Matrix.of_apply, ← hξ, ← dualMap_map, ht.2.2, hm, ht.1]

/-- A family of as many vectors as the rank says with a dual family of linear forms is a frame. -/
theorem span_range_eq_top_of_dual {b : X.obj} {v : Fin r → V.module b}
    {ξ : Fin r → Module.Dual (X.p.obj b) (V.module b)}
    (h : ∀ i j, ξ i (v j) = (1 : Matrix (Fin r) (Fin r) (X.p.obj b)) i j) :
    Submodule.span (X.p.obj b) (Set.range v) = ⊤ := by
  let Ξ : V.module b →ₗ[X.p.obj b] Fin r → X.p.obj b := LinearMap.pi ξ
  have hΞ (c : Fin r → X.p.obj b) : Ξ (∑ j, c j • v j) = c := funext fun i => by
    simp [Ξ, h, Matrix.one_apply]
  have hb : Function.Bijective Ξ :=
    Module.bijective_of_surjective_of_rankAtStalk_eq (fun c => ⟨_, hΞ c⟩) fun m hm => by
      have := PrimeSpectrum.nontrivial ⟨m, hm.isPrime⟩
      rw [V.rankAtStalk_eq, Module.rankAtStalk_eq_finrank_of_free]
      simp
  refine Submodule.eq_top_iff'.2 fun u => ?_
  rw [← hb.1 (hΞ (Ξ u))]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Frames are represented by smooth algebras.** -/
theorem hasSmoothElements_frames : ClassicalPrestack.HasSmoothElements V.frames := fun a => by
  obtain ⟨b, g, v, ξ, hg, hd, hu⟩ := V.exists_dualFamily a r
  refine ⟨b, g, ⟨v, V.span_range_eq_top_of_dual hd⟩, hg, fun {c} f x => ?_⟩
  have hx (i j) : (V.basis x).coord i (x.1 j) = (1 : Matrix (Fin r) (Fin r) (X.p.obj c)) i j := by
    rw [← V.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Matrix.one_apply]
    simp only [eq_comm]
  obtain ⟨h, ⟨hf, hv, -⟩, hu'⟩ := hu f hx
  refine ⟨h, ⟨hf, Subtype.ext (funext hv)⟩, fun t ht => ?_⟩
  have hv' (i) : V.map t (v i) = x.1 i := congrFun (congrArg Subtype.val ht.2) i
  refine hu' t ⟨ht.1, hv', fun i => LinearMap.ext_on x.2 ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [hx, ← hv', dualMap_map, hd]
  exact congrFun (congrFun (Matrix.map_one (X.p.map t).hom (map_zero _) (map_one _)) i) j

/-- **Dual pairs are represented by smooth algebras.** -/
theorem hasSmoothElements_dualPairs : ClassicalPrestack.HasSmoothElements V.dualPairs := fun a => by
  obtain ⟨b, g, v, ξ, hg, hd, hu⟩ := V.exists_dualFamily a 1
  refine ⟨b, g, ⟨(v 0, ξ 0), hd 0 0⟩, hg, fun {c} f x => ?_⟩
  obtain ⟨h, ⟨hf, hv, hξ⟩, hu'⟩ := hu f (v' := fun _ => x.1.1) (ξ' := fun _ => x.1.2)
    fun i j => by rw [x.2, Subsingleton.elim i j, Matrix.one_apply_eq]
  refine ⟨h, ⟨hf, Subtype.ext (Prod.ext (hv 0) (hξ 0))⟩, fun t ht => hu' t ⟨ht.1, fun i => ?_,
    fun i => ?_⟩⟩
  · exact Subsingleton.elim 0 i ▸ congrArg (fun p => p.1.1) ht.2
  · exact Subsingleton.elim 0 i ▸ congrArg (fun p => p.1.2) ht.2

end LanglandsStatement.StackBundle

/-- Pairs of elements are represented by smooth algebras. -/
theorem DerivedGeometry.ClassicalPrestack.HasSmoothElements.prod {k : Type u} [CommRing k]
    {X : ClassicalPrestack k} {F G : X.obj ⥤ Type u} (hF : HasSmoothElements F)
    (hG : HasSmoothElements G) : HasSmoothElements (FunctorToTypes.prod F G) := fun a => by
  obtain ⟨b, m, e, hm, hu⟩ := hF a
  obtain ⟨c, n, x, hn, hv⟩ := hG b
  refine ⟨c, m ≫ n, (F.map n e, x), ?_, fun {d} f y => ?_⟩
  · rw [Functor.map_comp]
    exact hm.comp hn
  have hc (t : c ⟶ d) : F.map t (F.map n e) = F.map (n ≫ t) e :=
    (ConcreteCategory.congr_hom (F.map_comp n t) e).symm
  obtain ⟨g, ⟨rfl, hg⟩, hgu⟩ := hu f y.1
  obtain ⟨h, ⟨rfl, hh⟩, hhu⟩ := hv g y.2
  refine ⟨h, ⟨Category.assoc _ _ _, Prod.ext ?_ hh⟩, fun t ht => hhu t ⟨hgu _ ⟨?_, ?_⟩, ?_⟩⟩
  · exact (hc h).trans hg
  · exact (Category.assoc _ _ _).symm.trans ht.1
  · exact (hc t).symm.trans (congrArg Prod.fst ht.2)
  · exact congrArg Prod.snd ht.2

end
