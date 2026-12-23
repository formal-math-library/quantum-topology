import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve

/-!
# Maps and products of adjoint pairs

Maps of multi-simplicial spaces carry adjoint pairs to adjoint pairs, and two adjoint pairs give
one in the product.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

section Map

variable {X Y : MultiSimplicialSpace.{0} (n + 2)} (R : X ⟶ Y)

/-- A map on the levels `X_{1, 1}`. -/
abbrev mapCells {a b : ℕ} (U : Simplices (X.slice.obj (op ⦋a⦌)) b) :
    Simplices (Y.slice.obj (op ⦋a⦌)) b :=
  Object.map (sliceMap (sliceMap R (op ⦋a⦌)) (op ⦋b⦌)) U

/-- Maps commute with horizontal faces. -/
theorem horizontalFace_map {a b : ℕ} (i : Fin (a + 2))
    (W : Simplices (X.slice.obj (op ⦋a + 1⦌)) b) :
    horizontalFace i (mapCells R W) = mapCells R (horizontalFace i W) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (R.naturality _) _) W).symm

/-- Maps send identity cells to identity cells. -/
theorem identityCell_map {x y : X.Object} (f : (Hom x y).Object) :
    mapCells R (identityCell f) = identityCell (Object.map (mapHom R x y) f) :=
  map_degenerate (sliceMap R _) f.1 _

/-- Maps preserve prisms. -/
theorem IsPrism.map {W : Simplices (X.slice.obj (op ⦋2⦌)) 1}
    {first second : Simplices (X.slice.obj (op ⦋1⦌)) 1} {s t : X.Simplices 2}
    (h : IsPrism W first second s t) :
    IsPrism (mapCells R W) (mapCells R first) (mapCells R second)
      (Object.map (sliceMap R _) s) (Object.map (sliceMap R _) t) := by
  obtain ⟨h₂, h₀, hs, ht⟩ := h
  exact ⟨(horizontalFace_map R 2 W).trans (congrArg _ h₂),
    (horizontalFace_map R 0 W).trans (congrArg _ h₀),
    (face_map (sliceMap R _) 1 W).trans ((congrArg _ hs).trans
      (map_degenerate (sliceMap R _) s _)),
    (face_map (sliceMap R _) 0 W).trans ((congrArg _ ht).trans
      (map_degenerate (sliceMap R _) t _))⟩

/-- Maps preserve composites to identities. -/
theorem ComposesToIdentity.map {x y : X.Object} {f : (Hom x y).Object}
    {U V : Simplices (X.slice.obj (op ⦋1⦌)) 1} (h : ComposesToIdentity f U V) :
    ComposesToIdentity (Object.map (mapHom R x y) f) (mapCells R U) (mapCells R V) := by
  obtain ⟨P, w, h₂, h₀, h₁, hw⟩ := h
  refine ⟨mapCells R P, Object.map (mapHom (mapHom R x y) f f) w,
    (face_map (sliceMap R _) 2 P).trans (congrArg _ h₂),
    (face_map (sliceMap R _) 0 P).trans (congrArg _ h₀),
    (face_map (sliceMap R _) 1 P).trans (congrArg _ h₁), ?_⟩
  exact (π₀_mk_map (mapHom (mapHom R x y) f f) hw).trans
    (congrArg SSet.π₀.mk (map_identity (mapHom R x y) f))

/-- Maps preserve adjoint pairs. -/
theorem IsAdjointPair.map {x y : X.Object} {f : (Hom x y).Object} {g : (Hom y x).Object}
    (h : IsAdjointPair f g) :
    IsAdjointPair (Object.map (mapHom R x y) f) (Object.map (mapHom R y x) g) := by
  obtain ⟨b, a, β, α, u, v, hβ, hα, ⟨T, W, V, hT₃, hT₀, hW, hV, hc⟩,
    ⟨T', W', V', hT₃', hT₀', hW', hV', hc'⟩⟩ := h
  have hu : ∃ u' : (Hom (identity (x.map R)) (Object.map (mapHom R x x) b)).Object,
      ((homι (x.map R) (x.map R)).app _).app _ u'.1 =
        mapCells R (((homι x x).app _).app _ u.1) := by
    have key : ∀ (i : (Hom (x.map R) (x.map R)).Object),
        Object.map (mapHom R x x) (identity x) = i →
          ∃ u' : (Hom i (Object.map (mapHom R x x) b)).Object,
          ((homι (x.map R) (x.map R)).app _).app _ u'.1 =
            mapCells R (((homι x x).app _).app _ u.1) := by
      rintro _ rfl
      exact ⟨Object.map (mapHom (mapHom R x x) (identity x) b) u, rfl⟩
    exact key _ (map_identity R x)
  have hv : ∃ v' : (Hom (Object.map (mapHom R y y) a) (identity (y.map R))).Object,
      ((homι (y.map R) (y.map R)).app _).app _ v'.1 =
        mapCells R (((homι y y).app _).app _ v.1) := by
    have key : ∀ (i : (Hom (y.map R) (y.map R)).Object),
        Object.map (mapHom R y y) (identity y) = i →
          ∃ v' : (Hom (Object.map (mapHom R y y) a) i).Object,
          ((homι (y.map R) (y.map R)).app _).app _ v'.1 =
            mapCells R (((homι y y).app _).app _ v.1) := by
      rintro _ rfl
      exact ⟨Object.map (mapHom (mapHom R y y) a (identity y)) v, rfl⟩
    exact key _ (map_identity R y)
  obtain ⟨u', hu⟩ := hu
  obtain ⟨v', hv⟩ := hv
  have hdeg : ∀ {l : ℕ} (i : Fin (l + 1)) (σ : X.Simplices l),
      degeneracy i (Object.map (sliceMap R _) σ) = Object.map (sliceMap R _) (degeneracy i σ) :=
    fun i σ ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (R.naturality _) _) σ).symm
  refine ⟨_, _, Object.map (sliceMap R _) β, Object.map (sliceMap R _) α, u', v', hβ.map R,
    hα.map R, ⟨Object.map (sliceMap R _) T, mapCells R W, mapCells R V,
      (face_map R 3 T).trans (congrArg _ hT₃), (face_map R 0 T).trans (congrArg _ hT₀), ?_, ?_,
      ?_⟩, ⟨Object.map (sliceMap R _) T', mapCells R W', mapCells R V',
      (face_map R 3 T').trans (congrArg _ hT₃'), (face_map R 0 T').trans (congrArg _ hT₀'), ?_, ?_,
      ?_⟩⟩
  · rw [hu, ← identityCell_map, face_map]
    exact (hdeg 0 f.1).symm ▸ hW.map R
  · rw [hv, ← identityCell_map, face_map]
    exact (hdeg 1 f.1).symm ▸ hV.map R
  · rw [horizontalFace_map, horizontalFace_map]
    exact hc.map R
  · rw [hu, ← identityCell_map, face_map]
    exact (hdeg 1 g.1).symm ▸ hW'.map R
  · rw [hv, ← identityCell_map, face_map]
    exact (hdeg 0 g.1).symm ▸ hV'.map R
  · rw [horizontalFace_map, horizontalFace_map]
    exact hc'.map R

end Map

section Product

variable {X K : MultiSimplicialSpace.{0} (n + 1)}

/-- Two objects as one of the product. -/
abbrev pairObject (x : X.Object) (a : K.Object) : (X ⊗ K).Object := (x, a)

/-- Pairs of morphisms as morphisms between pairs. -/
def pairHom (x y : X.Object) (a b : K.Object) :
    Hom x y ⊗ Hom a b ⟶ Hom (pairObject x a) (pairObject y b) where
  app k := SSet.Subcomplex.lift (((homι x y).app k) ⊗ₘ ((homι a b).app k)) (by
    rintro l _ ⟨⟨σ, τ⟩, rfl⟩
    have key : ∀ (z : X.Object) (c : K.Object) (p : ((X.slice.obj (op ⦋0⦌)).obj k).obj l)
        (q : ((K.slice.obj (op ⦋0⦌)).obj k).obj l),
        p ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z k.unop)).obj l →
        q ∈ (SSet.Subcomplex.ofSimplex (objectSimplex c k.unop)).obj l →
        (show (((X ⊗ K).slice.obj (op ⦋0⦌)).obj k).obj l from (p, q)) ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex (pairObject z c) k.unop)).obj l := by
      intro z c p q hp hq
      obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hp
      obtain ⟨φ', hφ'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hq
      obtain rfl : φ = φ' := SimplexCategory.isTerminalZero.hom_ext _ _
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨φ, Prod.ext hφ hφ'⟩
    exact ⟨key _ _ _ _ σ.2.1 τ.2.1, key _ _ _ _ σ.2.2 τ.2.2⟩)
  naturality k k' g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A pair of morphisms as a morphism between pairs. -/
def pairMorphism {x y : X.Object} {a b : K.Object} (f : (Hom x y).Object) (k : (Hom a b).Object) :
    (Hom (pairObject x a) (pairObject y b)).Object :=
  Object.map (pairHom x y a b) ((f, k) : (Hom x y ⊗ Hom a b).Object)

/-- Points whose projections lie in one component each lie in one component. -/
theorem π₀_mk_pair {S T : SSet.{0}} {s s' : S _⦋0⦌} {t t' : T _⦋0⦌}
    (hs : SSet.π₀.mk s = SSet.π₀.mk s') (ht : SSet.π₀.mk t = SSet.π₀.mk t') :
    SSet.π₀.mk (X := S ⊗ T) (s, t) = SSet.π₀.mk (X := S ⊗ T) (s', t') := by
  have h₁ := congrArg
    (SSet.mapπ₀ (CartesianMonoidalCategory.lift (𝟙 S) (SSet.const t))) hs
  have h₂ := congrArg
    (SSet.mapπ₀ (CartesianMonoidalCategory.lift (SSet.const s') (𝟙 T))) ht
  have pt : ∀ {A B : SSet.{0}} (b : B _⦋0⦌) (a : A _⦋0⦌),
      (SSet.const b : A ⟶ B).app _ a = b := fun b a ↦ by
    change _ = b
    simp
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁ h₂
  have e₁ : ∀ u : S _⦋0⦌, (CartesianMonoidalCategory.lift (𝟙 S) (SSet.const t)).app (op ⦋0⦌) u =
      ((u, t) : (S ⊗ T : SSet.{0}) _⦋0⦌) := fun u ↦ Prod.ext rfl (pt t u)
  have e₂ : ∀ u : T _⦋0⦌, (CartesianMonoidalCategory.lift (SSet.const s') (𝟙 T)).app (op ⦋0⦌) u =
      ((s', u) : (S ⊗ T : SSet.{0}) _⦋0⦌) := fun u ↦ Prod.ext (pt s' u) rfl
  rw [e₁, e₁] at h₁
  rw [e₂, e₂] at h₂
  exact h₁.trans h₂

end Product

section ProductPair

variable {X K : MultiSimplicialSpace.{0} (n + 2)} {x y z : X.Object} {c d e : K.Object}

/-- Two simplices in the first direction as one of the product. -/
abbrev pairSimplices {a : ℕ} (σ : X.Simplices a) (τ : K.Simplices a) : (X ⊗ K).Simplices a :=
  (σ, τ)

/-- Two simplices in the first two directions as one of the product. -/
abbrev pairCells {a b : ℕ} (U : Simplices (X.slice.obj (op ⦋a⦌)) b)
    (U' : Simplices (K.slice.obj (op ⦋a⦌)) b) : Simplices ((X ⊗ K).slice.obj (op ⦋a⦌)) b :=
  (U, U')

/-- A pair of 2-morphisms as a 2-morphism between pairs. -/
abbrev pairTwoMorphism {f f' : (Hom x y).Object} {k k' : (Hom c d).Object}
    (w : (Hom f f').Object) (w' : (Hom k k').Object) :
    (Hom (pairMorphism f k) (pairMorphism f' k')).Object :=
  Object.map (mapHom (pairHom x y c d) _ _) (pairMorphism w w')

/-- Pairs of composites are composites. -/
theorem IsComposite.pair {f : (Hom x y).Object} {g : (Hom y z).Object} {h : (Hom x z).Object}
    {k : (Hom c d).Object} {k' : (Hom d e).Object} {l : (Hom c e).Object} {σ : X.Simplices 2}
    {τ : K.Simplices 2} (H : IsComposite f g h σ) (H' : IsComposite k k' l τ) :
    IsComposite (pairMorphism f k) (pairMorphism g k') (pairMorphism h l) (pairSimplices σ τ) :=
  ⟨Prod.ext H.1 H'.1, Prod.ext H.2.1 H'.2.1, Prod.ext H.2.2 H'.2.2⟩

/-- Pairs of prisms are prisms. -/
theorem IsPrism.pair {W : Simplices (X.slice.obj (op ⦋2⦌)) 1}
    {W' : Simplices (K.slice.obj (op ⦋2⦌)) 1}
    {U V : Simplices (X.slice.obj (op ⦋1⦌)) 1} {U' V' : Simplices (K.slice.obj (op ⦋1⦌)) 1}
    {s t : X.Simplices 2} {s' t' : K.Simplices 2} (H : IsPrism W U V s t)
    (H' : IsPrism W' U' V' s' t') :
    IsPrism (pairCells W W') (pairCells U U') (pairCells V V') (pairSimplices s s')
      (pairSimplices t t') :=
  ⟨Prod.ext H.1 H'.1, Prod.ext H.2.1 H'.2.1, Prod.ext H.2.2.1 H'.2.2.1,
    Prod.ext H.2.2.2 H'.2.2.2⟩

/-- Pairs of composites to identities are composites to identities. -/
theorem ComposesToIdentity.pair {f : (Hom x y).Object} {k : (Hom c d).Object}
    {U V : Simplices (X.slice.obj (op ⦋1⦌)) 1} {U' V' : Simplices (K.slice.obj (op ⦋1⦌)) 1}
    (H : ComposesToIdentity f U V) (H' : ComposesToIdentity k U' V') :
    ComposesToIdentity (pairMorphism f k) (pairCells U U') (pairCells V V') := by
  obtain ⟨P, w, h₂, h₀, h₁, hw⟩ := H
  obtain ⟨P', w', h₂', h₀', h₁', hw'⟩ := H'
  refine ⟨pairCells P P', pairTwoMorphism w w', Prod.ext h₂ h₂', Prod.ext h₀ h₀',
    Prod.ext h₁ h₁', ?_⟩
  exact (π₀_mk_map (mapHom (pairHom x y c d) _ _) (π₀_mk_map (pairHom f f k k)
    (π₀_mk_pair hw hw'))).trans (congrArg SSet.π₀.mk (Subtype.ext rfl))

/-- The pair of two identities is the identity of the pair. -/
theorem pairMorphism_identity (x : X.Object) (c : K.Object) :
    pairMorphism (identity x) (identity c) = identity (pairObject x c) :=
  Subtype.ext rfl

/-- The identity cell of a pair of morphisms is the pair of the identity cells. -/
theorem identityCell_pair (f : (Hom x y).Object) (k : (Hom c d).Object) :
    identityCell (pairMorphism f k) = pairCells (identityCell f) (identityCell k) :=
  rfl

/-- The inclusion of a pair of 2-morphisms is the pair of the inclusions. -/
theorem homι_pairTwoMorphism {f f' : (Hom x y).Object} {k k' : (Hom c d).Object}
    (w : (Hom f f').Object) (w' : (Hom k k').Object) :
    ((homι (pairObject x c) (pairObject y d)).app _).app _ (pairTwoMorphism w w').1 =
      pairCells (((homι x y).app _).app _ w.1) (((homι c d).app _).app _ w'.1) :=
  rfl

/-- A degeneracy of a pair of edges is the pair of the degeneracies. -/
theorem degeneracy_pairMorphism (i : Fin 2) (f : (Hom x y).Object) (k : (Hom c d).Object) :
    degeneracy i (pairMorphism f k).1 = pairSimplices (degeneracy i f.1) (degeneracy i k.1) :=
  rfl

/-- A face of a pair of simplices is the pair of the faces. -/
theorem face_pairSimplices {a : ℕ} (i : Fin (a + 2)) (σ : X.Simplices (a + 1))
    (τ : K.Simplices (a + 1)) :
    face i (pairSimplices σ τ) = pairSimplices (face i σ) (face i τ) :=
  rfl

/-- A horizontal face of a pair of cells is the pair of the horizontal faces. -/
theorem horizontalFace_pairCells {a b : ℕ} (i : Fin (a + 2))
    (U : Simplices (X.slice.obj (op ⦋a + 1⦌)) b) (U' : Simplices (K.slice.obj (op ⦋a + 1⦌)) b) :
    horizontalFace i (pairCells U U') = pairCells (horizontalFace i U) (horizontalFace i U') :=
  rfl

/-- Two adjoint pairs give one in the product. -/
theorem IsAdjointPair.pair {f : (Hom x y).Object} {g : (Hom y x).Object}
    (h : IsAdjointPair f g) {k : (Hom c d).Object} {k' : (Hom d c).Object}
    (h' : IsAdjointPair k k') : IsAdjointPair (pairMorphism f k) (pairMorphism g k') := by
  obtain ⟨b, a, β, α, u, v, hβ, hα, ⟨T, W, V, hT, hT', hW, hV, hc⟩,
    ⟨T₂, W₂, V₂, hT₂, hT₂', hW₂, hV₂, hc₂⟩⟩ := h
  obtain ⟨b', a', β', α', u', v', hβ', hα', ⟨S, Q, R, hS, hS', hQ, hR, hd⟩,
    ⟨S₂, Q₂, R₂, hS₂, hS₂', hQ₂, hR₂, hd₂⟩⟩ := h'
  obtain ⟨u'', hu⟩ : ∃ w : (Hom (identity (pairObject x c)) (pairMorphism b b')).Object,
      ((homι (pairObject x c) (pairObject x c)).app _).app _ w.1 =
        pairCells (((homι x x).app _).app _ u.1) (((homι c c).app _).app _ u'.1) :=
    pairMorphism_identity x c ▸ ⟨pairTwoMorphism u u', homι_pairTwoMorphism u u'⟩
  obtain ⟨v'', hv⟩ : ∃ w : (Hom (pairMorphism a a') (identity (pairObject y d))).Object,
      ((homι (pairObject y d) (pairObject y d)).app _).app _ w.1 =
        pairCells (((homι y y).app _).app _ v.1) (((homι d d).app _).app _ v'.1) :=
    pairMorphism_identity y d ▸ ⟨pairTwoMorphism v v', homι_pairTwoMorphism v v'⟩
  refine ⟨pairMorphism b b', pairMorphism a a', pairSimplices β β', pairSimplices α α', u'', v'',
    hβ.pair hβ', hα.pair hα', ⟨pairSimplices T S, pairCells W Q, pairCells V R, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨pairSimplices T₂ S₂, pairCells W₂ Q₂, pairCells V₂ R₂, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [face_pairSimplices, horizontalFace_pairCells, identityCell_pair,
      degeneracy_pairMorphism, hu, hv]
  · rw [hT, hS]
  · rw [hT', hS']
  · exact hW.pair hQ
  · exact hV.pair hR
  · exact hc.pair hd
  · rw [hT₂, hS₂]
  · rw [hT₂', hS₂']
  · exact hW₂.pair hQ₂
  · exact hV₂.pair hR₂
  · exact hc₂.pair hd₂

end ProductPair

end Canon.MultiSimplicialSpace
