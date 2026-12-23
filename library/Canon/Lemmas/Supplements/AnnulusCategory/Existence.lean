/-
The category of the annulus exists.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Monoidal
import Canon.Lemmas.Supplements.AnnulusCategory.DenseLaws
import Canon.Lemmas.Supplements.AnnulusCategory.LoopBalancing
import Canon.Lemmas.Supplements.AnnulusCategory.LoopLaws
import Canon.Lemmas.Supplements.AnnulusCategory.Loops
import Canon.Lemmas.Supplements.AnnulusCategory.Words
import Canon.Lemmas.FurtherNotions.KellyProduct.Cocompletion
import Canon.Lemmas.FurtherNotions.KellyProduct.TensorCategory

/-!
# The category of the annulus exists

Every braided tensor category `A` has a category of the annulus.  The words in some small family of
objects are dense in `A`.  With loops, they form a small monoidal category, and the category of the
annulus is its cocompletion under `A`.

* `Supplements.exists_isAnnulusCategory`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor FurtherNotions.KellyProduct
open BraidedDualizability.TensDual (IsCocontDense)
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace Supplements

namespace Loops

/-- The tensor product of the discs with loops extends to their cocompletion. -/
theorem exists_denseTensor {k : Type u} [Field k] {X : Type u} [SmallCategory X]
    [MonoidalCategory X] [BraidedCategory X]
    {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    (hA : IsPrTensor k A)
    {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [IsLocallyPresentable.{u} P]
    (V : X ⥤ A) [V.Monoidal] (t : LoopCategory X ⥤ P) [(nerve k t).Full] [(nerve k t).Faithful]
    (ht : ∀ F, (nerve k t).essImage F ↔ (nerve k V).essImage ((universal X).functor.op ⋙ F)) :
    Nonempty (DenseTensor k t) := by
  have := hA.locallyPresentable
  obtain ⟨h₁, h₂⟩ := hA.isCocontinuousBilinear_curriedTensor
  have hl (x : LoopCategory X) (l : P) :
      (nerve k t).essImage ((nerve k (tensorLeft x ⋙ t)).obj l) :=
    essImage_nerve_endofunctor ht (S := tensorLeft (base x)) (S' := tensorLeft x)
      (h₁ (V.obj (base x)))
      (NatIso.ofComponents (fun y => Functor.Monoidal.μIso V _ _) fun f => by simp)
      (NatIso.ofComponents (fun y => Iso.refl _) fun f =>
        (Category.comp_id _).trans ((mulLeft_disc _ f).trans (Category.id_comp _).symm)) l
  have hr (x : LoopCategory X) (l : P) :
      (nerve k t).essImage ((nerve k (tensorRight x ⋙ t)).obj l) :=
    essImage_nerve_endofunctor ht (S := tensorRight (base x)) (S' := tensorRight x)
      (h₂ (V.obj (base x)))
      (NatIso.ofComponents (fun y => Functor.Monoidal.μIso V _ _) fun f => by simp)
      (NatIso.ofComponents (fun y => Iso.refl _) fun f =>
        (Category.comp_id _).trans ((mulRight_disc f _).trans (Category.id_comp _).symm)) l
  obtain ⟨T, hT, ⟨e⟩⟩ := FurtherNotions.KellyProduct.exists_bifunctor t t
    (curriedTensor (LoopCategory X) ⋙ (Functor.whiskeringRight _ _ P).obj t) hr hl
  exact ⟨⟨T, hT, fun X Y => (e.app X).app Y,
    fun f Y => congrArg (fun t => t.app Y) (e.hom.naturality f),
    fun X _ _ g => (e.hom.app X).naturality g⟩⟩

section

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] {C : Type*} {c : C → A}
  {P : Type*} [Category* P] [MonoidalCategory P]
  {t : LoopCategory (Words c) ⥤ P} {I : A ⥤ P}
  (e : words c ⋙ I ≅ (universal (Words c)).functor ⋙ t)

/-- The value of `I` at a word. -/
def atWord (x : Words c) : I.obj ((words c).obj x) ≅ t.obj (point x) := e.app x

/-- The value of `I` at a tensor product of two words. -/
def atWords (x y : Words c) : I.obj ((words c).obj x ⊗ (words c).obj y) ≅ t.obj (point (x ⊗ y)) :=
  e.app (x ⊗ y)

variable [t.Monoidal] [I.Monoidal] [NatTrans.IsMonoidal e.hom] {ν : I ≅ I}
  (hν : ∀ x, ν.hom.app ((words c).obj x) ≫ (atWord e x).hom =
    (atWord e x).hom ≫ t.map (discLoop x).hom)

include hν

/-- The loop of a word. -/
theorem besideLoop_words (x y : Words c) :
    besideLoop I ν ((words c).obj x) ((words c).obj y) ≫ (atWords e x y).hom =
      (atWords e x y).hom ≫ t.map (loop x y) := by
  have h₁ : μ I ((words c).obj x) ((words c).obj y) ≫ (atWords e x y).hom =
      ((atWord e x).hom ⊗ₘ (atWord e y).hom) ≫ μ t (point x) (point y) := by
    have h : (μ I ((words c).obj x) ((words c).obj y) ≫ I.map (𝟙 _)) ≫ (atWords e x y).hom =
        ((atWord e x).hom ⊗ₘ (atWord e y).hom) ≫ μ t (point x) (point y) ≫ t.map (𝟙 _) :=
      NatTrans.IsMonoidal.tensor (τ := e.hom) x y
    simpa using h
  have h₂ : (atWords e x y).hom = δ I ((words c).obj x) ((words c).obj y) ≫
      ((atWord e x).hom ⊗ₘ (atWord e y).hom) ≫ μ t (point x) (point y) := by
    rw [← h₁, Functor.Monoidal.δ_μ_assoc]
  have h₃ : t.obj (point x) ◁ t.map (discLoop y).hom ≫ μ t (point x) (point y) =
      μ t (point x) (point y) ≫ t.map (loop x y) := by
    rw [← mulLeft_discLoop]
    exact Functor.LaxMonoidal.μ_natural_right t (point x) (discLoop y).hom
  rw [besideLoop, Category.assoc, Category.assoc, h₁, h₂, Category.assoc, Category.assoc, ← h₃,
    tensorHom_def', Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hν,
    MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]

end

section

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {C : Type u} {c : C → A}
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {t : LoopCategory (Words c) ⥤ P} [t.Monoidal] {I : A ⥤ P} [I.Monoidal]
  (e : words c ⋙ I ≅ (universal (Words c)).functor ⋙ t) [NatTrans.IsMonoidal e.hom] {ν : I ≅ I}
  (hν : ∀ x, ν.hom.app ((words c).obj x) ≫ (atWord e x).hom =
    (atWord e x).hom ≫ t.map (discLoop x).hom)
  (hV : IsCocontDense k (words c)) (hI : IsCocontinuousLinear k I)
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]

include hν hV hI

/-- A transformation of balanced functors comes from exactly one transformation on the
cocompletion. -/
theorem existsUnique_natTrans (ht : IsCocontDense k t) {G H : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hH : IsCocontinuousLinear k H) (θ : I ⋙ G ⟶ I ⋙ H)
    (hθ : ∀ X Y, G.map (goRound I ν X Y).hom ≫ θ.app (Y ⊗ X) =
      θ.app (X ⊗ Y) ≫ H.map (goRound I ν X Y).hom) :
    ∃! θ' : G ⟶ H, ∀ X, θ'.app (I.obj X) = θ.app X := by
  have hl (X Y : A) : G.map (besideLoop I ν X Y) ≫ θ.app (X ⊗ Y) =
      θ.app (X ⊗ Y) ≫ H.map (besideLoop I ν X Y) := by
    have h := θ.naturality (β_ X Y).inv
    change G.map (I.map _) ≫ _ = _ ≫ H.map (I.map _) at h
    rw [besideLoop_eq, G.map_comp, H.map_comp, Category.assoc, h, reassoc_of% hθ]
  let σ : (universal (Words c)).functor ⋙ t ⋙ G ⟶ (universal (Words c)).functor ⋙ t ⋙ H :=
    Functor.whiskerRight e.inv G ≫ Functor.whiskerLeft (words c) θ ≫ Functor.whiskerRight e.hom H
  let σ' : t ⋙ G ⟶ t ⋙ H := natTrans σ fun x y => by
    have h : t.map (loop x y) ≫ (atWords e x y).inv =
        (atWords e x y).inv ≫ besideLoop I ν ((words c).obj x) ((words c).obj y) := by
      rw [Iso.eq_inv_comp, ← reassoc_of% besideLoop_words e hν, Iso.hom_inv_id, Category.comp_id]
    change G.map (t.map (loop x y)) ≫ G.map (atWords e x y).inv ≫ θ.app _ ≫
      H.map (atWords e x y).hom = (G.map (atWords e x y).inv ≫ θ.app _ ≫
        H.map (atWords e x y).hom) ≫ H.map (t.map (loop x y))
    rw [← G.map_comp_assoc, h, G.map_comp_assoc, reassoc_of% hl, Category.assoc, Category.assoc,
      ← H.map_comp, ← H.map_comp, besideLoop_words e hν]
  obtain ⟨γ, hγ⟩ := ht.exists_natTrans hG hH σ'.app fun f => σ'.naturality f
  have hw (γ : G ⟶ H) (x : Words c) : γ.app (t.obj (point x)) = G.map (atWord e x).inv ≫
      γ.app (I.obj ((words c).obj x)) ≫ H.map (atWord e x).hom := by
    rw [← γ.naturality, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
  have hγ' (X : A) : γ.app (I.obj X) = θ.app X := by
    refine hV.app_eq (F := I ⋙ G) (G := I ⋙ H) (hI.comp k hG) (hI.comp k hH)
      (fun X => γ.app (I.obj X)) θ.app (fun f => γ.naturality _) (fun f => θ.naturality f)
      (fun x => ?_) X
    have h : G.map (atWord e x).inv ≫ γ.app (I.obj ((words c).obj x)) ≫ H.map (atWord e x).hom =
        G.map (atWord e x).inv ≫ θ.app ((words c).obj x) ≫ H.map (atWord e x).hom :=
      (hw γ x).symm.trans (hγ (point x))
    rwa [cancel_epi, cancel_mono] at h
  exact ⟨γ, hγ', fun γ' h => ht.natTrans_ext hG hH fun w =>
    (hw γ' (base w)).trans (by rw [h, ← hγ', ← hw])⟩

/-- Every balanced functor comes from a functor on the cocompletion. -/
theorem exists_functor [(nerve k t).Full] [(nerve k t).Faithful] [IsLocallyPresentable.{u} A]
    (he : ∀ F, (nerve k t).essImage F ↔
      (nerve k (words c)).essImage ((universal (Words c)).functor.op ⋙ F))
    (hA : IsCocontinuousBilinear k (curriedTensor A)) (hT : IsAnnulusBalancing I (goRound I ν))
    {G : A ⥤ L} (hG : IsCocontinuousLinear k G) {b : ∀ X Y : A, G.obj (X ⊗ Y) ≅ G.obj (Y ⊗ X)}
    (hb : IsAnnulusBalancing G b) :
    ∃ (G' : P ⥤ L) (_ : IsCocontinuousLinear k G') (i : I ⋙ G' ≅ G), ∀ X Y,
      G'.map (goRound I ν X Y).hom ≫ i.hom.app (Y ⊗ X) = i.hom.app (X ⊗ Y) ≫ (b X Y).hom := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} L
  let Φ : LoopedFunctor (Words c) L := (LoopedFunctor.ofBalancing hb).words
  let j : (universal (Words c)).functor ⋙ lift Φ ≅ words c ⋙ G :=
    NatIso.ofComponents (fun x => Iso.refl _) fun f =>
      (Category.comp_id _).trans ((lift_map Φ f).trans (Category.id_comp _).symm)
  obtain ⟨G', hG', ⟨i⟩⟩ := exists_extension (k := k) t (lift Φ) fun l => (he _).2
    ((essImage_nerve_comp (words c) hG l).ofIso
      (Functor.isoWhiskerRight (NatIso.op j) ((linearYoneda k L).obj l)))
  let p (x : Words c) : G'.obj (t.obj (point x)) ≅ G.obj ((words c).obj x) := i.app (point x)
  let q (x y : Words c) : G'.obj (t.obj (point (x ⊗ y))) ≅
      G.obj ((words c).obj x ⊗ (words c).obj y) := i.app (point (x ⊗ y))
  obtain ⟨γ, hγ⟩ := hV.exists_natIso (hI.comp k hG') hG (fun x => G'.mapIso (atWord e x) ≪≫ p x)
    fun {x y} f => by
      have h₁ : I.map ((words c).map f) ≫ (atWord e y).hom = (atWord e x).hom ≫ t.map (disc f) :=
        e.hom.naturality f
      have h₂ : G'.map (t.map (disc f)) ≫ (p y).hom = (p x).hom ≫ G.map ((words c).map f) :=
        (i.hom.naturality (disc f)).trans (congrArg (i.hom.app (point x) ≫ ·) (lift_map Φ f))
      change G'.map (I.map ((words c).map f)) ≫ G'.map (atWord e y).hom ≫ (p y).hom =
        (G'.map (atWord e x).hom ≫ (p x).hom) ≫ G.map ((words c).map f)
      rw [← G'.map_comp_assoc, h₁, G'.map_comp_assoc, h₂, Category.assoc]
  have hγ' {X Y : A} (f : X ⟶ Y) :
      G'.map (I.map f) ≫ γ.hom.app Y = γ.hom.app X ≫ G.map f := γ.hom.naturality f
  have hw (x y : Words c) : γ.hom.app ((words c).obj x ⊗ (words c).obj y) =
      G'.map (atWords e x y).hom ≫ (q x y).hom := hγ (x ⊗ y)
  have hl (x y : Words c) :
      G'.map (goRound I ν ((words c).obj x) ((words c).obj y)).hom ≫ γ.hom.app _ =
        γ.hom.app _ ≫ (b ((words c).obj x) ((words c).obj y)).hom := by
    have h₁ : (goRound I ν ((words c).obj x) ((words c).obj y)).hom =
        besideLoop I ν ((words c).obj x) ((words c).obj y) ≫ I.map (β_ _ _).hom := by
      simp [besideLoop_eq]
    have h₂ : G'.map (t.map (loop x y)) ≫ (q x y).hom = (q x y).hom ≫
        (b ((words c).obj x) ((words c).obj y)).hom ≫ G.map (β_ _ _).inv :=
      (i.hom.naturality (loop x y)).trans
        (congrArg (i.hom.app (point (x ⊗ y)) ≫ ·) (lift_loop Φ x y))
    rw [h₁, G'.map_comp, Category.assoc, hγ', hw, Category.assoc, ← G'.map_comp_assoc,
      besideLoop_words e hν, G'.map_comp_assoc, reassoc_of% h₂]
    simp
  obtain ⟨h₁, h₂⟩ := hA
  have hn {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
      G'.map (I.map (f ⊗ₘ g)) ≫ G'.map (goRound I ν X' Y').hom ≫ γ.hom.app (Y' ⊗ X') =
        (G'.map (goRound I ν X Y).hom ≫ γ.hom.app (Y ⊗ X)) ≫ G.map (g ⊗ₘ f) := by
    rw [← G'.map_comp_assoc, hT.naturality, G'.map_comp_assoc, hγ', Category.assoc]
  have hn' {X X' Y Y' : A} (f : X ⟶ X') (g : Y ⟶ Y') :
      G'.map (I.map (f ⊗ₘ g)) ≫ γ.hom.app (X' ⊗ Y') ≫ (b X' Y').hom =
        (γ.hom.app (X ⊗ Y) ≫ (b X Y).hom) ≫ G.map (g ⊗ₘ f) := by
    rw [reassoc_of% hγ', hb.naturality, Category.assoc]
  refine ⟨G', hG', γ, fun X Y => ?_⟩
  refine hV.app_eq (F := tensorRight Y ⋙ I ⋙ G') (G := tensorLeft Y ⋙ G)
    ((h₂ Y).comp k (hI.comp k hG')) ((h₁ Y).comp k hG)
    (fun X => G'.map (goRound I ν X Y).hom ≫ γ.hom.app (Y ⊗ X))
    (fun X => γ.hom.app (X ⊗ Y) ≫ (b X Y).hom) (fun f => by simpa using hn f (𝟙 Y))
    (fun f => by simpa using hn' f (𝟙 Y)) (fun x => ?_) X
  refine hV.app_eq (F := tensorLeft _ ⋙ I ⋙ G') (G := tensorRight _ ⋙ G)
    ((h₁ _).comp k (hI.comp k hG')) ((h₂ _).comp k hG)
    (fun Y => G'.map (goRound I ν ((words c).obj x) Y).hom ≫ γ.hom.app (Y ⊗ (words c).obj x))
    (fun Y => γ.hom.app ((words c).obj x ⊗ Y) ≫ (b ((words c).obj x) Y).hom)
    (fun g => by simpa using hn (𝟙 _) g) (fun g => by simpa using hn' (𝟙 _) g) (hl x) Y

end

end Loops

open Loops

/-- Every braided tensor category has a category of the annulus. -/
theorem exists_isAnnulusCategory (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] (hA : IsPrTensor k A) :
    ∃ (D : Type (u + 1)) (_ : Category.{u} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D) (I : A ⥤ D) (_ : I.Monoidal) (ν : I ≅ I),
      IsAnnulusCategory k I ν := by
  have := hA.locallyPresentable
  obtain ⟨C, c, _, _⟩ := exists_words k A
  obtain ⟨P, _, _, _, t, _, _, _, h⟩ :=
    exists_cocompletion (k := k) (words c) (universal (Words c)).functor
  obtain ⟨R⟩ := exists_denseTensor hA (words c) t h
  have ht := isCocontDense (k := k) t
  have hV := isCocontDense (k := k) (words c)
  let := R.monoidalCategory ht
  have hP := R.isPrTensor ht
  let := R.monoidal ht
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} P
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_extension (k := k) (words c) ((universal (Words c)).functor ⋙ t)
    fun l => (h _).1 ⟨l, ⟨Iso.refl _⟩⟩
  obtain ⟨_, _⟩ := hV.exists_monoidal hA hP hI e
  have he {x y : Words c} (f : x ⟶ y) : I.map ((words c).map f) ≫ (atWord e y).hom =
      (atWord e x).hom ≫ t.map (disc f) := e.hom.naturality f
  obtain ⟨ν, hν⟩ := hV.exists_natIso hI hI
    (fun x => atWord e x ≪≫ t.mapIso (discLoop x) ≪≫ (atWord e x).symm) fun {x y} f => by
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rw [reassoc_of% he, ← cancel_mono (atWord e y).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, he, Iso.inv_hom_id_assoc]
      rw [← t.map_comp, discLoop_naturality, t.map_comp]
  have hν' (x : Words c) : ν.hom.app ((words c).obj x) ≫ (atWord e x).hom =
      (atWord e x).hom ≫ t.map (discLoop x).hom := by
    simp [hν]
  have hl : AnnulusTensor.IsAnnulusAutomorphism I ν :=
    AnnulusTensor.isAnnulusAutomorphism_of_dense hA hP hV hI ν
      ((isAnnulusAutomorphism_loopIso.comp t).of_iso e (NatTrans.ext (funext hν')))
  exact ⟨P, _, _, _, _, I, _, ν,
    { __ := hl
      isPrTensor := hP
      isCocontinuousLinear := hI
      existsUnique_natTrans := fun L _ _ _ _ _ _ hG hH θ hθ =>
        existsUnique_natTrans e hν' hV hI ht hG hH θ hθ
      exists_functor := fun L _ _ _ _ _ hG _ hb =>
        exists_functor e hν' hV hI h hA.isCocontinuousBilinear_curriedTensor
          hl.isAnnulusBalancing_goRound hG hb }⟩

end Supplements
