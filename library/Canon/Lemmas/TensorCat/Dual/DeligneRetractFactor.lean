/-
Retracts of functors of one variable give retracts on a Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.LineatorGenerators

/-!
# Retracts on a Deligne tensor product

Let `T : M × N → P` and `T' : M' × N' → P'` be Deligne tensor products, and let endofunctors
`U` of `M` and `V` of `N` be natural retracts of `A ⋙ A'` and `B ⋙ B'`, for functors
`A : M ⥤ M'`, `B : N ⥤ N'` and back. If `H`, `G` and `G'` are right exact linear functors
given on pure tensors by `U ⊠ V`, `A ⊠ B` and `A' ⊠ B'`, then every value of `H` is a retract
of the value of `G'` at a value of `G`
(`TensorCat.IsDeligneTensorProduct.nonempty_retract_obj`). Such functors exist by the universal
property (`TensorCat.IsDeligneTensorProduct.exists_functor_app`).
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {M' : Type u} [Category.{v} M'] {N' : Type u} [Category.{v} N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- A right exact bilinear functor `F` is the restriction along a Deligne tensor product `T`
of a right exact linear functor, by isomorphisms natural in both variables. -/
theorem IsDeligneTensorProduct.exists_functor_app {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : M ⥤ N ⥤ L)
    (hF : IsRightExactBilinear k F) :
    ∃ (G : P ⥤ L) (e : ∀ m n, G.obj ((T.obj m).obj n) ≅ (F.obj m).obj n),
      IsRightExactLinear k G ∧ ∀ {m m'} {n n'} (f : m ⟶ m') (g : n ⟶ n'),
        G.map ((T.map f).app n ≫ (T.obj m').map g) ≫ (e m' n').hom =
          (e m n).hom ≫ (F.map f).app n ≫ (F.obj m').map g := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence L
  let Φ := postcompBilinear k L T hT.isRightExactBilinear
  let X : (rightExactBilinear k M N L).FullSubcategory := ⟨F, hF⟩
  let e := (rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso X)
  refine ⟨(Φ.objPreimage X).obj, fun m n => (e.app m).app n, (Φ.objPreimage X).property,
    fun {m m' n n'} f g => ?_⟩
  have h₁ := (e.hom.app m').naturality g
  have h₂ := congrArg (fun t => t.app n) (e.hom.naturality f)
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg (fun t => _ ≫ t) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ _) h₂).trans (Category.assoc _ _ _)))

/-- If `U` is a natural retract of `A ⋙ A'` and `V` of `B ⋙ B'`, and `H`, `G`, `G'` are right
exact linear functors given on pure tensors by `U ⊠ V`, `A ⊠ B` and `A' ⊠ B'`, then `H.obj z`
is a retract of `G'.obj (G.obj z)`. -/
theorem IsDeligneTensorProduct.nonempty_retract_obj {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) {T' : M' ⥤ N' ⥤ P'}
    {U : M ⥤ M} {V : N ⥤ N} {A : M ⥤ M'} {A' : M' ⥤ M} {B : N ⥤ N'} {B' : N' ⥤ N}
    (r : Retract U (A ⋙ A')) (r' : Retract V (B ⋙ B'))
    {H : P ⥤ P} (hH : IsRightExactLinear k H) {G : P ⥤ P'} (hG : IsRightExactLinear k G)
    {G' : P' ⥤ P} (hG' : IsRightExactLinear k G')
    (eH : ∀ m n, H.obj ((T.obj m).obj n) ≅ (T.obj (U.obj m)).obj (V.obj n))
    (heH : ∀ {m m'} {n n'} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ (eH m' n').hom =
        (eH m n).hom ≫ (T.map (U.map f)).app _ ≫ (T.obj _).map (V.map g))
    (eG : ∀ m n, G.obj ((T.obj m).obj n) ≅ (T'.obj (A.obj m)).obj (B.obj n))
    (heG : ∀ {m m'} {n n'} (f : m ⟶ m') (g : n ⟶ n'),
      G.map ((T.map f).app n ≫ (T.obj m').map g) ≫ (eG m' n').hom =
        (eG m n).hom ≫ (T'.map (A.map f)).app _ ≫ (T'.obj _).map (B.map g))
    (eG' : ∀ m n, G'.obj ((T'.obj m).obj n) ≅ (T.obj (A'.obj m)).obj (B'.obj n))
    (heG' : ∀ {m m'} {n n'} (f : m ⟶ m') (g : n ⟶ n'),
      G'.map ((T'.map f).app n ≫ (T'.obj m').map g) ≫ (eG' m' n').hom =
        (eG' m n).hom ≫ (T.map (A'.map f)).app _ ≫ (T.obj _).map (B'.map g))
    (z : P) : Nonempty (Retract (H.obj z) (G'.obj (G.obj z))) := by
  let tens : ∀ {m m' : M} {n n' : N}, (m ⟶ m') → (n ⟶ n') →
      ((T.obj m).obj n ⟶ (T.obj m').obj n') := fun f g => (T.map f).app _ ≫ (T.obj _).map g
  have htens : ∀ {m₁ m₂ m₃ : M} {n₁ n₂ n₃ : N} (f : m₁ ⟶ m₂) (f' : m₂ ⟶ m₃) (g : n₁ ⟶ n₂)
      (g' : n₂ ⟶ n₃), tens f g ≫ tens f' g' = tens (f ≫ f') (g ≫ g') := by
    intro m₁ m₂ m₃ n₁ n₂ n₃ f f' g g'
    simp only [tens, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [(T.map f').naturality_assoc g]
  let eK : ∀ m n, (G ⋙ G').obj ((T.obj m).obj n) ≅
      (T.obj (A'.obj (A.obj m))).obj (B'.obj (B.obj n)) :=
    fun m n => G'.mapIso (eG m n) ≪≫ eG' _ _
  have heK : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      (G ⋙ G').map (tens f g) ≫ (eK m' n').hom =
        (eK m n).hom ≫ tens (A'.map (A.map f)) (B'.map (B.map g)) := by
    intro m m' n n' f g
    simp only [eK, tens, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← G'.map_comp_assoc, heG f g, G'.map_comp_assoc, heG' (A.map f) (B.map g)]
  have hGG : IsRightExactLinear k (G ⋙ G') := hG.comp hG'
  obtain ⟨ι, hι⟩ := hT.exists_natTrans_app hT.abelian hH hGG
    (fun m n => (eH m n).hom ≫ tens (r.i.app m) (r'.i.app n) ≫ (eK m n).inv) (by
      intro m m' n n' f g
      have h₁ : tens (U.map f) (V.map g) ≫ tens (r.i.app m') (r'.i.app n') =
          tens (r.i.app m) (r'.i.app n) ≫ tens (A'.map (A.map f)) (B'.map (B.map g)) := by
        rw [htens, htens, r.i.naturality, r'.i.naturality]
        rfl
      change H.map (tens f g) ≫ _ = _ ≫ (G ⋙ G').map (tens f g)
      rw [reassoc_of% (heH f g), ← cancel_mono (eK m' n').hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, heK, Iso.inv_hom_id_assoc]
      exact congrArg (fun t => (eH m n).hom ≫ t) ((Category.assoc _ _ _).symm.trans h₁))
  obtain ⟨π, hπ⟩ := hT.exists_natTrans_app hT.abelian hGG hH
    (fun m n => (eK m n).hom ≫ tens (r.r.app m) (r'.r.app n) ≫ (eH m n).inv) (by
      intro m m' n n' f g
      have h₁ : tens (A'.map (A.map f)) (B'.map (B.map g)) ≫ tens (r.r.app m') (r'.r.app n') =
          tens (r.r.app m) (r'.r.app n) ≫ tens (U.map f) (V.map g) := by
        rw [htens, htens]
        exact congrArg₂ tens (r.r.naturality f) (r'.r.naturality g)
      change G'.map (G.map (tens f g)) ≫ _ = _ ≫ H.map (tens f g)
      rw [reassoc_of% (heK f g), ← cancel_mono (eH m' n').hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tens, heH,
        Iso.inv_hom_id_assoc]
      exact congrArg (fun t => (eK m n).hom ≫ t)
        ((Category.assoc _ _ _).symm.trans (h₁.trans (Category.assoc _ _ _))))
  have h : ι ≫ π = 𝟙 H := hT.natTrans_ext hT.abelian hH hH fun m n => by
    rw [NatTrans.comp_app, NatTrans.id_app, hι, hπ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h₁ : r.i.app m ≫ r.r.app m = 𝟙 _ := congrArg (fun t => t.app m) r.retract
    have h₂ : r'.i.app n ≫ r'.r.app n = 𝟙 _ := congrArg (fun t => t.app n) r'.retract
    have h₃ : tens (r.i.app m) (r'.i.app n) ≫ tens (r.r.app m) (r'.r.app n) = 𝟙 _ :=
      (htens _ _ _ _).trans (by rw [h₁, h₂]; simp [tens])
    exact (congrArg (fun t => (eH m n).hom ≫ t) ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ (eH m n).inv) h₃).trans (Category.id_comp _)))).trans
      (Iso.hom_inv_id _)
  exact ⟨{ i := ι.app z, r := π.app z, retract := congrArg (fun t => t.app z) h }⟩

end TensorCat
