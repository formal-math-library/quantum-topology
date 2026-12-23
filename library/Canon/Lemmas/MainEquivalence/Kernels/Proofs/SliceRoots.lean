import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceCone
import Canon.Lemmas.MainEquivalence.Lines.RootDescent

/-!
# Square roots under a slice descend

Let `G : Y ⟶ V` be fully faithful, and let every point of `V` come from `Y` smooth locally.  Let
`R` give square roots of a line at the points of `Y`, and let a point `z` have compatible morphisms
to the points of these roots over the slice of `G` at `v`.  The slice is the category of the points
under `z` that receive a morphism from one of these points, so the roots descend to a square root at
`z`.

## Main result

* `SatakeTheory.MainEquivalence.IsSliceCone.exists_root`
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral DerivedGeometry LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Y V Z : ClassicalPrestack k}

/-- The map of algebras of the value of a morphism of prestacks. -/
theorem basedFunctor_map {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory} {a b : Y.obj} (f : a ⟶ b) :
    V.p.map (G.map f) = eqToHom (G.w_obj a) ≫ Y.p.map f ≫ eqToHom (G.w_obj b).symm :=
  Functor.congr_hom G.w f

/-- Smooth maps of algebras and their images do not change under isomorphisms. -/
theorem smooth_and_mem_range_of_square {A A' B B' : CommAlgCat.{u} k} {f : A ⟶ B} {f' : A' ⟶ B'}
    {u : A ⟶ A'} [IsIso u] {w : B ⟶ B'} [IsIso w] (h : u ≫ f' = f ≫ w)
    (hf : f.hom.toRingHom.Smooth) {p : PrimeSpectrum A'}
    (hp : PrimeSpectrum.comap u.hom.toRingHom p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom)) :
    f'.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f'.hom.toRingHom) := by
  have hbij {A B : CommAlgCat.{u} k} (g : A ⟶ B) [IsIso g] : Function.Bijective g.hom :=
    (CommAlgCat.algEquivOfIso (asIso g)).bijective
  have hc {A B C : CommAlgCat.{u} k} (a : A ⟶ B) (b : B ⟶ C) (q : PrimeSpectrum C) :
      PrimeSpectrum.comap (a ≫ b).hom.toRingHom q =
        PrimeSpectrum.comap a.hom.toRingHom (PrimeSpectrum.comap b.hom.toRingHom q) := rfl
  have hi {A B : CommAlgCat.{u} k} {a : A ⟶ B} {b : B ⟶ A} (h : a ≫ b = 𝟙 A)
      (q : PrimeSpectrum A) :
      PrimeSpectrum.comap a.hom.toRingHom (PrimeSpectrum.comap b.hom.toRingHom q) = q := by
    rw [← hc, h]
    rfl
  obtain rfl : f' = inv u ≫ f ≫ w := by rw [← h, IsIso.inv_hom_id_assoc]
  refine ⟨((RingHom.Smooth.of_bijective (hbij (inv u))).comp hf).comp
    (RingHom.Smooth.of_bijective (hbij w)), ?_⟩
  obtain ⟨q, hq⟩ := hp
  refine ⟨PrimeSpectrum.comap (inv w).hom.toRingHom q, ?_⟩
  rw [hc, hc, hi (IsIso.hom_inv_id w), hq, hi (IsIso.inv_hom_id u)]

variable {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory} {v : V.obj}
  (hG : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (y : V.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

include hG in
/-- The slice covers its base. -/
theorem exists_slice_smooth [IsReduced (V.p.obj v)] (p : PrimeSpectrum (V.p.obj v)) :
    ∃ a : (sliceTotal G v).obj, (V.p.map a.2).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (V.p.map a.2).hom.toRingHom) := by
  obtain ⟨y, m, ⟨y₀, ⟨g⟩⟩, hm, hp⟩ := hG v inferInstance p
  obtain ⟨y', φ, ε, hφ⟩ := Y.exists_lift_iso y₀ (eqToHom (G.w_obj y₀).symm ≫ V.p.map g)
  obtain ⟨θ, hθ, -⟩ := V.exists_factor g (G.map φ) (ε.hom ≫ eqToHom (G.w_obj y').symm) (by
    rw [basedFunctor_map, hφ]
    simp)
  have : IsIso (V.p.map θ) := hθ ▸ inferInstance
  exact ⟨⟨y', m ≫ θ⟩, smooth_and_mem_range_of_square (u := 𝟙 _) (w := V.p.map θ) (f := V.p.map m)
    ((Category.id_comp _).trans (V.p.map_comp m θ)) hm hp⟩

namespace IsSliceCone

section Under

variable {R : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {z : Z.obj} {e : V.p.obj v ⟶ Z.p.obj z}
  {t : ∀ a : (sliceTotal G v).obj, z ⟶ R.obj a.1} (ht : IsSliceCone G R v z e t)

/-- The slice as points under the cone. -/
def toUnder : (sliceTotal G v).obj ⥤ Under z where
  obj a := Under.mk (t a)
  map f := Under.homMk (R.map f.1) (ht.naturality f)
  map_id a := by
    ext
    exact R.map_id _
  map_comp f g := by
    ext
    exact R.map_comp _ _

/-- Points under a point of the slice are isomorphic to points of the slice. -/
theorem exists_iso_toUnder {a : (sliceTotal G v).obj} {b : Under z} (g : ht.toUnder.obj a ⟶ b) :
    ∃ a', Nonempty (ht.toUnder.obj a' ≅ b) := by
  let g₁ : R.obj a.1 ⟶ b.right := g.right
  obtain ⟨y, m, ε, hm⟩ := Y.exists_lift_iso a.1 (eqToHom (R.w_obj a.1).symm ≫ Z.p.map g₁)
  let a' : (sliceTotal G v).obj := ⟨y, a.2 ≫ G.map m⟩
  have hm' : Z.p.map g₁ = Z.p.map (R.map m) ≫ eqToHom (R.w_obj y) ≫ ε.inv := by
    rw [basedFunctor_map, hm]
    simp
  obtain ⟨χ, hχ, hχ'⟩ := Z.exists_factor (R.map m) g₁ _ hm'
  have : IsIso (Z.p.map χ) := hχ ▸ inferInstance
  have hi : IsIso χ := ClassicalPrestack.isIso_of_isIso_map χ
  refine ⟨a', ⟨Under.isoMk (@asIso _ _ _ _ χ hi) ?_⟩⟩
  have h : t a ≫ R.map m = t a' := ht.naturality (a := a) (b := a') ⟨m, rfl⟩
  have hg : t a ≫ g₁ = b.hom := Under.w g
  exact (congrArg (· ≫ χ) h.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (t a ≫ ·) hχ').trans hg))

variable (hff : ∀ z z' : Y.obj, Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))

include hff

theorem faithful_toUnder : ht.toUnder.Faithful where
  map_injective {a b} f g h := by
    refine CategoryOfElements.ext _ _ _ ((hff _ _).1 (V.hom_ext_of_factor a.2 ?_
      (f.2.trans g.2.symm)))
    have h' : Z.p.map (R.map f.1) = Z.p.map (R.map g.1) := congrArg (fun h => Z.p.map h.right) h
    rw [basedFunctor_map, basedFunctor_map, cancel_epi, cancel_mono] at h'
    rw [basedFunctor_map, basedFunctor_map, h']

theorem full_toUnder : ht.toUnder.Full where
  map_surjective {a b} g := by
    let g₁ : R.obj a.1 ⟶ R.obj b.1 := g.right
    have hg : t a ≫ g₁ = t b := Under.w g
    have h : V.p.map b.2 = V.p.map a.2 ≫ eqToHom ((G.w_obj a.1).trans (R.w_obj a.1).symm) ≫
        Z.p.map g₁ ≫ eqToHom ((G.w_obj b.1).trans (R.w_obj b.1).symm).symm := by
      rw [← reassoc_of% ht.map_eq a, ← reassoc_of% Z.p.map_comp, hg, reassoc_of% ht.map_eq b]
      simp
    obtain ⟨χ, hχ, hχ'⟩ := V.exists_factor a.2 b.2 _ h
    obtain ⟨f, rfl⟩ := (hff _ _).2 χ
    refine ⟨⟨f, hχ'⟩, ?_⟩
    ext
    refine Z.hom_ext_of_factor (t a) ?_ ((ht.naturality ⟨f, hχ'⟩).trans hg.symm)
    have h₁ : Y.p.map f = eqToHom (G.w_obj a.1).symm ≫ V.p.map (G.map f) ≫
        eqToHom (G.w_obj b.1) := by
      rw [basedFunctor_map]
      simp
    have h₂ : Z.p.map (R.map f) = Z.p.map g₁ := by
      rw [basedFunctor_map, h₁, hχ]
      simp
    exact h₂

end Under

variable (hff : ∀ z z' : Y.obj, Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))

include hff hG

/-- **A point under the points of square roots over a slice** has a root under these roots. -/
theorem exists_root {L : StackLine Z}
    {R : Y.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory} [IsReduced (V.p.obj v)]
    {z : Z.obj} {e : V.p.obj v ⟶ Z.p.obj z} [IsIso e]
    {t : ∀ a : (sliceTotal G v).obj, z ⟶ (squareRootGerbeProj L).obj (R.obj a.1)}
    (ht : IsSliceCone G (R.comp (squareRootGerbeProj L)) v z e t) :
    ∃ (P : (squareRootGerbe L).obj) (i : z ⟶ (squareRootGerbeProj L).obj P) (_ : IsIso i)
      (m : ∀ a : (sliceTotal G v).obj, P ⟶ R.obj a.1),
      IsSliceCone G R v P (e ≫ Z.p.map i) m ∧
        ∀ a, i ≫ (squareRootGerbeProj L).map (m a) = t a := by
  let T : ObjectProperty (Under z) := fun b => ∃ a, Nonempty (ht.toUnder.obj a ⟶ b)
  have hT {b c : Under z} (f : b ⟶ c) : T b → T c := fun ⟨a, ⟨g⟩⟩ => ⟨a, ⟨g ≫ f⟩⟩
  have hcov (p : PrimeSpectrum (Z.p.obj z)) : ∃ b : Under z, T b ∧
      (Z.p.map b.hom).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Z.p.map b.hom).hom.toRingHom) := by
    obtain ⟨a, ha, hp⟩ := exists_slice_smooth hG (PrimeSpectrum.comap e.hom.toRingHom p)
    exact ⟨ht.toUnder.obj a, ⟨a, ⟨𝟙 _⟩⟩, smooth_and_mem_range_of_square (ht.map_eq a) ha hp⟩
  -- the slice is the category of these points
  let Ψ : (sliceTotal G v).obj ⥤ T.FullSubcategory := T.lift ht.toUnder fun a => ⟨a, ⟨𝟙 _⟩⟩
  have := ht.full_toUnder hff
  have := ht.faithful_toUnder hff
  have : Ψ.EssSurj := ⟨fun ⟨b, a, ⟨g⟩⟩ =>
    let ⟨a', ⟨i⟩⟩ := ht.exists_iso_toUnder g
    ⟨a', ⟨T.isoMk i⟩⟩⟩
  have : Ψ.IsEquivalence := { }
  let E := Ψ.asEquivalence
  let Q : (sliceTotal G v).obj ⥤ (squareRootGerbe L).obj := CategoryOfElements.π _ ⋙ R.toFunctor
  obtain ⟨P, i, hi, m, h₁, h₂⟩ := exists_root_of_cover z hT hcov (E.inverse ⋙ Q)
    (Functor.isoWhiskerRight E.counitIso (T.ι ⋙ Under.forget z))
  let μ (a : (sliceTotal G v).obj) : P ⟶ R.obj a.1 := m (Ψ.obj a) ≫ Q.map (E.unitInv.app a)
  have hμ (a : (sliceTotal G v).obj) : i ≫ (squareRootGerbeProj L).map (μ a) = t a := by
    let Q' : (sliceTotal G v).obj ⥤ Z.obj := Q ⋙ (squareRootGerbeProj L).toFunctor
    have h : i ≫ (squareRootGerbeProj L).map (m (Ψ.obj a)) = t a ≫ Q'.map (E.unit.app a) :=
      (h₁ (Ψ.obj a)).trans (congrArg (fun f => t a ≫ (T.ι.map f).right) (E.counitInv_app_functor a))
    have h' : Q'.map (E.unit.app a) ≫ Q'.map (E.unitInv.app a) = 𝟙 _ := by
      rw [← Q'.map_comp]
      exact (congrArg Q'.map (E.unitIso.hom_inv_id_app a)).trans (Q'.map_id _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q'.map (E.unitInv.app a)) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (t a ≫ ·) h').trans (Category.comp_id _))))
  refine ⟨P, i, hi, μ, ⟨fun a => ?_, fun {a b} f => ?_⟩, hμ⟩
  · refine Eq.trans ?_ (ht.map_eq a)
    rw [← hμ a]
    exact (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (Z.p.map_comp i _).symm)
  · have h : E.unitInv.app a ≫ f = E.inverse.map (Ψ.map f) ≫ E.unitInv.app b :=
      (E.unitInv.naturality f).symm
    refine (Category.assoc _ _ _).trans ((congrArg (m (Ψ.obj a) ≫ ·) ((Q.map_comp _ _).symm.trans
      ((congrArg Q.map h).trans (Q.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.map (E.unitInv.app b)) (h₂ (Ψ.map f)))

end IsSliceCone

end SatakeTheory.MainEquivalence

end
