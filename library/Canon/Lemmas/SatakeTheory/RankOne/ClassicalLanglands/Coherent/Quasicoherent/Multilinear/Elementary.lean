import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Universal
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor

/-!
# The elementary universal multilinear maps

The value one in the structure sheaf is universal among multilinear maps without variables, the
unit of inverse image among multilinear maps in one variable, and the pure tensors among bilinear
maps over the identity.

## Main definitions and results

* `Scheme.ComplexMultilinearMap.toUnit`, `isUniversal_toUnit`;
* `Scheme.ComplexMultilinearMap.toPullback`, `isUniversal_toPullback`;
* `Scheme.ComplexMultilinearMap.toTensor`, `isUniversal_toTensor`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

namespace ComplexMultilinearMap

open _root_.AlgebraicGeometry.Scheme.ComplexMultilinearMap

section Unit

variable (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι] [IsEmpty ι]
  (K : ι → CochainComplex X.Modules ℤ)

/-- The function one, as a section of degree zero of the structure sheaf. -/
def unitOne (V : Y.Opens) : Γ((unitComplex Y).X 0, V) :=
  Modules.Hom.app (singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule Y)).inv V
    (1 : Γ(Y, V))

theorem res_unitOne {V W : Y.Opens} (h : W ≤ V) :
    ((unitComplex Y).X 0).res h (unitOne V) = unitOne W :=
  (res_app _ h _).trans
    (congrArg _ (_root_.map_one (Y.presheaf.map (homOfLE h).op).hom))

/-- The multilinear map without variables with value one. -/
def toUnit : ComplexMultilinearMap f K (unitComplex Y) where
  app U _ n := if h : n = 0 then h ▸ unitOne (f ⁻¹ᵁ U) else 0
  app_eq_zero U x n h := by
    rw [dif_neg]
    simpa [Finset.univ_eq_empty] using Ne.symm (by simpa [Finset.univ_eq_empty] using h)
  map_add U x a := isEmptyElim a
  map_smul U x a := isEmptyElim a
  naturality {U V} i x n := by
    split_ifs with h
    · subst h
      exact res_unitOne (f.preimage_mono i.le)
    · exact map_zero _
  leibniz U x n := by
    rw [Finset.univ_eq_empty, Finset.sum_empty, single_obj_d, Modules.Hom.zero_app]
    rfl

theorem isUniversal_toUnit : (toUnit f K).IsUniversal := by
  intro n G φ
  have hx : ∀ {U : X.Opens} (x : ∀ a, GradedSection (K a) U), ∑ a, (x a).1 = 0 := fun x => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  by_cases hn : n = 0
  · subst hn
    let z : ∀ U : X.Opens, ∀ a, GradedSection (K a) U := fun _ => isEmptyElim
    let c : ∀ V : Y.Opens, Γ(G, V) := fun V =>
      G.res (show V ≤ f ⁻¹ᵁ ⊤ from le_top) (φ.app ⊤ (z ⊤))
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule Y)
    let H₀ : structureModule Y ⟶ G :=
      homOfSections (fun V => AddMonoidHom.mk' (fun r : Γ(Y, V) => r • c V)
          fun (r s : Γ(Y, V)) => add_smul r s _)
        (fun {W V} h r => by
          change (Y.presheaf.map (homOfLE h).op r : Γ(Y, V)) • c V =
            G.res h ((show Γ(Y, W) from r) • c W)
          rw [res_smul, res_res])
        (fun W r s => mul_smul r (show Γ(Y, W) from s) (c W))
    have hval : ∀ (H : (unitComplex Y).X 0 ⟶ G) (U : X.Opens) x,
        H.app (f ⁻¹ᵁ U) ((toUnit f K).app U x 0) =
          (e.inv ≫ H).app (f ⁻¹ᵁ U) (1 : Γ(Y, f ⁻¹ᵁ U)) := fun H U x => by
      exact congrArg (H.app _) (show (toUnit f K).app U x 0 = unitOne _ from by simp [toUnit])
    refine ⟨e.hom ≫ H₀, fun U x => ?_, fun H hH => ?_⟩
    · rw [hval, Iso.inv_hom_id_assoc]
      refine (homOfSections_app _ _ _ _ _).trans ?_
      refine (one_smul Γ(Y, f ⁻¹ᵁ U) (c (f ⁻¹ᵁ U))).trans ?_
      rw [ show x = fun a => (z ⊤ a).restrict (homOfLE (le_top : U ≤ ⊤)) from
        funext fun a => isEmptyElim a, ← φ.naturality]
    · rw [← e.hom_inv_id_assoc H]
      congr 1
      refine Modules.hom_ext _ _ fun V => ?_
      ext (r : Γ(Y, V))
      change (e.inv ≫ H).app V r = r • c V
      have h₁ : (e.inv ≫ H).app V (1 : Γ(Y, V)) = c V := by
        have h := congrArg (G.res (show V ≤ f ⁻¹ᵁ ⊤ from le_top)) (hH ⊤ (z ⊤))
        rw [hval, res_app] at h
        exact (congrArg _ (_root_.map_one (Y.presheaf.map
          (homOfLE (show V ≤ f ⁻¹ᵁ ⊤ from le_top)).op).hom)).symm.trans h
      rw [← h₁, ← Modules.Hom.app_smul]
      exact congrArg _ (mul_one r).symm
  · refine ⟨0, fun U x => ?_, fun H _ => (isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _⟩
    rw [φ.app_eq_zero U x (by rw [hx]; exact Ne.symm hn), Modules.Hom.zero_app]
    rfl

end Unit

section Pullback

variable (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
  (K : ι → CochainComplex X.Modules ℤ)

/-- The unit of inverse image, as a multilinear map in one variable. -/
def toPullback : ComplexMultilinearMap f K
    (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (K default)) where
  app U x n := pullbackSec f ((K default).X n) U ((ofUnique K).app U x n)
  app_eq_zero U x n h :=
    (congrArg (pullbackSec f _ U) ((ofUnique K).app_eq_zero U x n h)).trans (_root_.map_zero _)
  map_add U x a m v w n :=
    (congrArg (pullbackSec f _ U) ((ofUnique K).map_add U x a m v w n)).trans (_root_.map_add _ _ _)
  map_smul U x a m r v n :=
    (congrArg (pullbackSec f _ U) ((ofUnique K).map_smul U x a m r v n)).trans
      (pullbackSec_smul f _ U r _)
  naturality {U V} i x n :=
    (res_pullbackSec f _ i.le _).trans
      (congrArg (pullbackSec f _ U) ((ofUnique K).naturality i x n))
  leibniz U x n := by
    have h : ((Modules.pullback f).map ((K default).d n (n + 1))).app (f ⁻¹ᵁ U)
        (pullbackSec f ((K default).X n) U ((ofUnique K).app U x n)) =
        pullbackSec f ((K default).X (n + 1)) U
          (((K default).d n (n + 1)).app U ((ofUnique K).app U x n)) :=
      (congr(($((pullbackPushforwardAdjunction f).unit.naturality ((K default).d n (n + 1)))).app U
        ((ofUnique K).app U x n))).symm
    refine h.trans ((congrArg (pullbackSec f _ U) ((ofUnique K).leibniz U x n)).trans ?_)
    refine (_root_.map_sum (pullbackSec f _ U) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    exact map_zsmul (pullbackSec f _ U) _ _

theorem isUniversal_toPullback : (toPullback f K).IsUniversal := by
  intro n G φ
  have hdeg : ∀ {U : X.Opens} (x : ∀ a, GradedSection (K a) U), ∑ a, (x a).1 = (x default).1 :=
    fun x => Fintype.sum_unique _
  let z : ∀ U : X.Opens, ∀ a, GradedSection (K a) U := fun U a => ⟨n, 0⟩
  let H₀ : (K default).X n ⟶ (Modules.pushforward f).obj G :=
    homOfSections (fun U => AddMonoidHom.mk'
        (fun v => φ.app U (Function.update (z U) default ⟨n, v⟩))
        fun v w => φ.map_add U _ default n v w)
      (fun {W V} h v => by
        refine Eq.trans (congrArg (φ.app V) (funext fun a => ?_)) (φ.naturality h _).symm
        obtain rfl := Unique.eq_default a
        rw [Function.update_self, Function.update_self]
        rfl)
      (fun W r v => φ.map_smul W _ default n r v)
  let adj := pullbackPushforwardAdjunction f
  have hval : ∀ (H : (Modules.pullback f).obj ((K default).X n) ⟶ G) (U : X.Opens)
      (x : ∀ a, GradedSection (K a) U), H.app (f ⁻¹ᵁ U) ((toPullback f K).app U x n) =
        (adj.homEquiv _ _ H).app U ((x default).component n) := fun H U x => by
    rw [Adjunction.homEquiv_unit]
    rfl
  have hx : ∀ (U : X.Opens) (x : ∀ a, GradedSection (K a) U),
      H₀.app U ((x default).component n) = φ.app U x := fun U x => by
    by_cases h : (x default).1 = n
    · subst h
      rw [GradedSection.component_self]
      refine congrArg (φ.app U) (funext fun a => ?_)
      obtain rfl := Unique.eq_default a
      exact Function.update_self _ _ _
    · rw [GradedSection.component_of_ne _ h, _root_.map_zero,
        φ.app_eq_zero U x (by rwa [hdeg])]
  refine ⟨(adj.homEquiv _ _).symm H₀, fun U x => ?_, fun H hH => ?_⟩
  · refine (hval ((adj.homEquiv _ _).symm H₀) U x).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hx U x
  · refine (Equiv.eq_symm_apply (adj.homEquiv _ _)).2 ?_
    refine Modules.hom_ext _ _ fun U => ?_
    ext v
    have h := (hval H U (Function.update (z U) default ⟨n, v⟩)).symm.trans
      ((hH U _).trans (hx U _).symm)
    rw [Function.update_self, GradedSection.component_self ⟨n, v⟩] at h
    exact h

end Pullback

section Pairs

/-- Values on pairs of homogeneous sections that form a bilinear map of complexes. -/
structure PairValues (L M T : CochainComplex X.Modules ℤ) where
  /-- The value on a pair in a degree. -/
  val (U : X.Opens) (s : GradedSection L U) (t : GradedSection M U) (n : ℤ) : Γ(T.X n, U)
  eq_zero (U : X.Opens) (s : GradedSection L U) (t : GradedSection M U) (n : ℤ)
    (h : s.1 + t.1 ≠ n) : val U s t n = 0
  add_left (U : X.Opens) (p : ℤ) (v v' : Γ(L.X p, U)) (t : GradedSection M U) (n : ℤ) :
    val U ⟨p, v + v'⟩ t n = val U ⟨p, v⟩ t n + val U ⟨p, v'⟩ t n
  add_right (U : X.Opens) (s : GradedSection L U) (q : ℤ) (w w' : Γ(M.X q, U)) (n : ℤ) :
    val U s ⟨q, w + w'⟩ n = val U s ⟨q, w⟩ n + val U s ⟨q, w'⟩ n
  smul_left (U : X.Opens) (r : Γ(X, U)) (p : ℤ) (v : Γ(L.X p, U)) (t : GradedSection M U)
    (n : ℤ) : val U ⟨p, r • v⟩ t n = r • val U ⟨p, v⟩ t n
  smul_right (U : X.Opens) (r : Γ(X, U)) (s : GradedSection L U) (q : ℤ) (w : Γ(M.X q, U))
    (n : ℤ) : val U s ⟨q, r • w⟩ n = r • val U s ⟨q, w⟩ n
  res {U V : X.Opens} (i : U ⟶ V) (s : GradedSection L V) (t : GradedSection M V) (n : ℤ) :
    (T.X n).res i.le (val V s t n) = val U (s.restrict i) (t.restrict i) n
  d (U : X.Opens) (s : GradedSection L U) (t : GradedSection M U) (n : ℤ) :
    (T.d n (n + 1)).app U (val U s t n) =
      val U s.differential t (n + 1) + s.1.negOnePow • val U s t.differential (n + 1)

variable {K : Fin 2 → CochainComplex X.Modules ℤ} {T : CochainComplex X.Modules ℤ}

/-- A bilinear map over the identity, from its values on pairs of homogeneous sections. -/
def ofPairs (b : PairValues (K 0) (K 1) T) : ComplexMultilinearMap (𝟙 X) K T where
  app U x n := b.val U (x 0) (x 1) n
  app_eq_zero U x n h := b.eq_zero _ _ _ _ (by rwa [Fin.sum_univ_two] at h)
  map_add U x a m v w n := by
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
        Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0)]
      exact b.add_left U m v w _ n
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
        Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
      exact b.add_right U _ m v w n
  map_smul U x a m r v n := by
    have hr : (Scheme.Hom.app (𝟙 X) U) r = r :=
      ConcreteCategory.congr_hom (Scheme.Hom.id_app U) r
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
        Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0)]
      exact (b.smul_left U r m v _ n).trans (congrArg (· • _) hr.symm)
    · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
        Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
      exact (b.smul_right U r _ m v n).trans (congrArg (· • _) hr.symm)
  naturality {U V} i x n := b.res i _ _ n
  leibniz U x n := by
    refine (b.d U (x 0) (x 1) n).trans ?_
    rw [Fin.sum_univ_two, Function.update_self, Function.update_self,
      Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
      show Finset.univ.filter (· < (0 : Fin 2)) = ∅ from by decide,
      show Finset.univ.filter (· < (1 : Fin 2)) = {0} from by decide,
      Finset.sum_empty, Finset.sum_singleton, Int.negOnePow_zero, one_smul]

end Pairs

section Total

variable {C : Type*} [Category* C] [Preadditive C] (H : C ⥤ C ⥤ C) [H.PreservesZeroMorphisms]
  [∀ A, (H.obj A).PreservesZeroMorphisms] (L M : CochainComplex C ℤ)
  [HasMapBifunctor L M H (ComplexShape.up ℤ)]

/-- The differential of a total complex on a summand. -/
theorem ιMapBifunctor_d (p q : ℤ) :
    ιMapBifunctor L M H (ComplexShape.up ℤ) p q (p + q) rfl ≫
        (mapBifunctor L M H (ComplexShape.up ℤ)).d (p + q) (p + q + 1) =
      (H.map (L.d p (p + 1))).app (M.X q) ≫
          ιMapBifunctor L M H (ComplexShape.up ℤ) (p + 1) q (p + q + 1) (by simp; omega) +
        p.negOnePow • ((H.obj (L.X p)).map (M.d q (q + 1)) ≫
          ιMapBifunctor L M H (ComplexShape.up ℤ) p (q + 1) (p + q + 1) (by simp; omega)) := by
  have hp : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  have hq : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂, mapBifunctor.d₁_eq _ _ _ _ hp q _ (by simp; omega),
    mapBifunctor.d₂_eq _ _ _ _ p hq _ (by simp; omega),
    show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) =
      1 from rfl, one_smul]
  rfl

end Total

section Tensor

variable {L M : CochainComplex X.Modules ℤ}

/-- The inclusion of the product of two terms in the tensor product of complexes. -/
def tensorInclusion (L M : CochainComplex X.Modules ℤ) (p q n : ℤ) (h : p + q = n) :
    ((tensorFunctor X).obj (L.X p)).obj (M.X q) ⟶ (tensorComplex L M).X n :=
  ιMapBifunctor L M (tensorFunctor X) (ComplexShape.up ℤ) p q n h

/-- The product of two homogeneous sections, in a given degree. -/
def tensorValue {U : X.Opens} (s : GradedSection L U) (t : GradedSection M U) (n : ℤ) :
    Γ((tensorComplex L M).X n, U) :=
  if h : s.1 + t.1 = n then
    (tensorInclusion L M s.1 t.1 n h).app U
      (tensorProductSection (L.X s.1) (M.X t.1) U (s.2 ⊗ₜ t.2))
  else 0

theorem tensorValue_eq {U : X.Opens} (p q : ℤ) (v : Γ(L.X p, U)) (w : Γ(M.X q, U))
    (n : ℤ) (h : p + q = n) : tensorValue ⟨p, v⟩ ⟨q, w⟩ n =
      (tensorInclusion L M p q n h).app U
        (tensorProductSection (L.X p) (M.X q) U (v ⊗ₜ w)) :=
  dif_pos h

/-- The differential of a product of terms. -/
theorem tensorInclusion_d (p q : ℤ) :
    tensorInclusion L M p q (p + q) rfl ≫ (tensorComplex L M).d (p + q) (p + q + 1) =
      tensorMap (L.d p (p + 1)) (𝟙 (M.X q)) ≫
          tensorInclusion L M (p + 1) q (p + q + 1) (by omega) +
        p.negOnePow • (tensorMap (𝟙 (L.X p)) (M.d q (q + 1)) ≫
          tensorInclusion L M p (q + 1) (p + q + 1) (by omega)) :=
  ιMapBifunctor_d (tensorFunctor X) L M p q

/-- Maps out of the tensor product of complexes, on the inclusions. -/
theorem tensorInclusion_desc {G : X.Modules} {n : ℤ}
    (f : ∀ p q, p + q = n → (((tensorFunctor X).obj (L.X p)).obj (M.X q) ⟶ G)) (p q : ℤ)
    (h : p + q = n) :
    tensorInclusion L M p q n h ≫
      (mapBifunctorDesc (K₁ := L) (K₂ := M) (F := tensorFunctor X) (c := ComplexShape.up ℤ) f :
        (tensorComplex L M).X n ⟶ G) = f p q h :=
  ι_mapBifunctorDesc _ _ _ _

/-- The differential of a product. -/
theorem d_tensorValue {U : X.Opens} (s : GradedSection L U) (t : GradedSection M U)
    (n : ℤ) : ((tensorComplex L M).d n (n + 1)).app U (tensorValue s t n) =
      tensorValue s.differential t (n + 1) +
        s.1.negOnePow • tensorValue s t.differential (n + 1) := by
  obtain ⟨p, v⟩ := s
  obtain ⟨q, w⟩ := t
  by_cases h : p + q = n
  · subst h
    rw [tensorValue_eq p q v w _ rfl]
    refine (congr(($(tensorInclusion_d (L := L) (M := M) p q)).app U
      (tensorProductSection (L.X p) (M.X q) U (v ⊗ₜ w)))).trans ?_
    rw [GradedSection.differential, GradedSection.differential]
    dsimp only
    rw [tensorValue_eq (p + 1) q _ w _ (by omega), tensorValue_eq p (q + 1) v _ _ (by omega),
      Modules.Hom.add_app]
    refine (AddMonoidHom.add_apply _ _ _).trans ?_
    congr 1
    · exact congrArg (Modules.Hom.app (tensorInclusion L M (p + 1) q (p + q + 1) (by omega)) U)
        (tensorMap_tensorProductSection (L.d p (p + 1)) (𝟙 _) U v w)
    · rw [Units.smul_def, Units.smul_def]
      have hz : ∀ {A B : X.Modules} (z : ℤ) (a : A ⟶ B) (x : Γ(A, U)),
          (z • a).app U x = z • a.app U x := by
        intro A B z a x
        exact map_zsmul (AddMonoidHom.mk' (fun a : A ⟶ B => a.app U x) fun a b => rfl) z a
      refine (hz _ _ _).trans (congrArg (_ • ·) ?_)
      rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact congrArg (Modules.Hom.app (tensorInclusion L M p (q + 1) (p + q + 1) (by omega)) U)
        (tensorMap_tensorProductSection (𝟙 _) (M.d q (q + 1)) U v w)
  · simp only [tensorValue, GradedSection.differential]
    rw [dif_neg h, dif_neg (by omega), dif_neg (by omega), _root_.map_zero, smul_zero, add_zero]

theorem tensorValue_add_left {U : X.Opens} (p : ℤ) (v v' : Γ(L.X p, U))
    (t : GradedSection M U) (n : ℤ) : tensorValue ⟨p, v + v'⟩ t n =
      tensorValue ⟨p, v⟩ t n + tensorValue ⟨p, v'⟩ t n := by
  obtain ⟨q, w⟩ := t
  by_cases h : p + q = n
  · rw [tensorValue_eq p q _ w n h, tensorValue_eq p q v w n h, tensorValue_eq p q v' w n h,
      TensorProduct.add_tmul]
    exact (congrArg _ (_root_.map_add _ _ _)).trans (_root_.map_add _ _ _)
  · simp only [tensorValue, dif_neg h, add_zero]

theorem tensorValue_add_right {U : X.Opens} (s : GradedSection L U) (q : ℤ)
    (w w' : Γ(M.X q, U)) (n : ℤ) : tensorValue s ⟨q, w + w'⟩ n =
      tensorValue s ⟨q, w⟩ n + tensorValue s ⟨q, w'⟩ n := by
  obtain ⟨p, v⟩ := s
  by_cases h : p + q = n
  · rw [tensorValue_eq p q v _ n h, tensorValue_eq p q v w n h, tensorValue_eq p q v w' n h,
      TensorProduct.tmul_add]
    exact (congrArg _ (_root_.map_add _ _ _)).trans (_root_.map_add _ _ _)
  · simp only [tensorValue, dif_neg h, add_zero]

theorem tensorValue_smul_left {U : X.Opens} (r : Γ(X, U)) (p : ℤ) (v : Γ(L.X p, U))
    (t : GradedSection M U) (n : ℤ) :
    tensorValue ⟨p, r • v⟩ t n = r • tensorValue ⟨p, v⟩ t n := by
  obtain ⟨q, w⟩ := t
  by_cases h : p + q = n
  · rw [tensorValue_eq p q _ w n h, tensorValue_eq p q v w n h, ← TensorProduct.smul_tmul']
    exact (congrArg _ (tensorProductSection_smul _ _ U r _)).trans (Modules.Hom.app_smul _ _ _)
  · simp only [tensorValue, dif_neg h, smul_zero]

theorem tensorValue_smul_right {U : X.Opens} (r : Γ(X, U)) (s : GradedSection L U) (q : ℤ)
    (w : Γ(M.X q, U)) (n : ℤ) :
    tensorValue s ⟨q, r • w⟩ n = r • tensorValue s ⟨q, w⟩ n := by
  obtain ⟨p, v⟩ := s
  by_cases h : p + q = n
  · rw [tensorValue_eq p q v _ n h, tensorValue_eq p q v w n h, TensorProduct.tmul_smul]
    exact (congrArg _ (tensorProductSection_smul _ _ U r _)).trans (Modules.Hom.app_smul _ _ _)
  · simp only [tensorValue, dif_neg h, smul_zero]

theorem res_tensorValue {U V : X.Opens} (i : U ⟶ V) (s : GradedSection L V)
    (t : GradedSection M V) (n : ℤ) :
    ((tensorComplex L M).X n).res i.le (tensorValue s t n) =
      tensorValue (s.restrict i) (t.restrict i) n := by
  simp only [tensorValue, GradedSection.restrict]
  split_ifs with h
  · exact (res_app (tensorInclusion L M _ _ n h) i.le _).trans
      (congrArg _ (res_tensorProductSection_tmul _ _ i.le _ _))
  · exact _root_.map_zero _

/-- The pure tensors, as values on pairs. -/
def tensorPairs (L M : CochainComplex X.Modules ℤ) : PairValues L M (tensorComplex L M) where
  val _ s t n := tensorValue s t n
  eq_zero _ _ _ _ h := dif_neg h
  add_left _ p v v' t n := tensorValue_add_left p v v' t n
  add_right _ s q w w' n := tensorValue_add_right s q w w' n
  smul_left _ r p v t n := tensorValue_smul_left r p v t n
  smul_right _ r s q w n := tensorValue_smul_right r s q w n
  res i s t n := res_tensorValue i s t n
  d _ s t n := d_tensorValue s t n

variable (K : Fin 2 → CochainComplex X.Modules ℤ)

/-- The pure tensors, as a bilinear map. -/
def toTensor : ComplexMultilinearMap (𝟙 X) K (tensorComplex (K 0) (K 1)) :=
  ofPairs (tensorPairs (K 0) (K 1))

theorem isUniversal_toTensor : (toTensor K).IsUniversal := by
  intro n G φ
  let y : ∀ (U : X.Opens) (p q : ℤ), Γ((K 0).X p, U) → Γ((K 1).X q, U) →
      ∀ a, GradedSection (K a) U :=
    fun U p q v w => Fin.cons (α := fun a => GradedSection (K a) U) (⟨p, v⟩)
      (Fin.cons (α := fun a : Fin 1 => GradedSection (K a.succ) U) (⟨q, w⟩) (fun a => a.elim0))
  have hy₀ : ∀ (U : X.Opens) p q v v' w, y U p q v' w =
      Function.update (y U p q v w) 0 ⟨p, v'⟩ := fun U p q v v' w => by
    funext a; fin_cases a <;> simp [y]
  have hy₁ : ∀ (U : X.Opens) p q v w w', y U p q v w' =
      Function.update (y U p q v w) 1 ⟨q, w'⟩ := fun U p q v w w' => by
    funext a; fin_cases a <;> simp [y]
  have hid : ∀ (U : X.Opens) (r : Γ(X, U)), (Scheme.Hom.app (𝟙 X) U) r = r := fun U r =>
    ConcreteCategory.congr_hom (Scheme.Hom.id_app U) r
  let b : ∀ (p q : ℤ) (U : X.Opens),
      Γ((K 0).X p, U) →ₗ[Γ(X, U)] Γ((K 1).X q, U) →ₗ[Γ(X, U)] Γ(G, U) := fun p q U =>
    LinearMap.mk₂ Γ(X, U) (fun v w => φ.app U (y U p q v w))
      (fun v v' w => by
        rw [hy₀ U p q 0 v, hy₀ U p q 0 v', hy₀ U p q 0 (v + v')]
        exact φ.map_add U _ 0 p v v')
      (fun r v w => by
        rw [hy₀ U p q 0 v, hy₀ U p q 0 (r • v)]
        exact (φ.map_smul U _ 0 p r v).trans (congrArg (· • φ.app U _) (hid U r)))
      (fun v w w' => by
        rw [hy₁ U p q v 0 w, hy₁ U p q v 0 w', hy₁ U p q v 0 (w + w')]
        exact φ.map_add U _ 1 q w w')
      (fun r v w => by
        rw [hy₁ U p q v 0 w, hy₁ U p q v 0 (r • w)]
        exact (φ.map_smul U _ 1 q r w).trans (congrArg (· • φ.app U _) (hid U r)))
  have hb : ∀ (p q : ℤ) (U V : X.Opens) (h : V ≤ U) v w,
      sectionRes G h (b p q U v w) = b p q V (sectionRes _ h v) (sectionRes _ h w) :=
    fun p q U V h v w => (φ.naturality h _).trans (congrArg (φ.app V) (funext fun a => by
      fin_cases a <;> rfl))
  have hyx : ∀ (U : X.Opens) (x : ∀ a, GradedSection (K a) U),
      y U (x 0).1 (x 1).1 (x 0).2 (x 1).2 = x := fun U x => by
    funext a; fin_cases a <;> rfl
  refine ⟨mapBifunctorDesc fun p q _ => tensorDesc (b p q) (hb p q), fun U x => ?_,
    fun H hH => ?_⟩
  · change (mapBifunctorDesc _ : _ ⟶ G).app U (tensorValue (x 0) (x 1) n) = φ.app U x
    by_cases h : (x 0).1 + (x 1).1 = n
    · rw [tensorValue_eq _ _ _ _ _ h, ← ConcreteCategory.comp_apply, ← Modules.Hom.comp_app]
      erw [tensorInclusion_desc]
      exact (tensorDesc_tensorProductSection _ _ _ _ _).trans (congrArg (φ.app U) (hyx U x))
    · rw [show tensorValue (x 0) (x 1) n = 0 from dif_neg h, _root_.map_zero,
        φ.app_eq_zero U x (by rwa [Fin.sum_univ_two])]
  · refine mapBifunctor.hom_ext fun p q h => ?_
    rw [ι_mapBifunctorDesc]
    refine tensor_hom_ext fun U v w => ?_
    rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    refine Eq.trans ?_ (tensorDesc_tensorProductSection (b p q) (hb p q) U v w).symm
    have h' := hH U (y U p q v w)
    exact (congrArg (H.app U) (tensorValue_eq p q v w n h)).symm.trans h'

end Tensor

end ComplexMultilinearMap

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
