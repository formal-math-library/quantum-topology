import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitSpaces
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ValuesAlong

/-!
# Comparisons of the sheaves of words

Let the labels of words have values on two families of spaces with points, and let there be maps
between these spaces.  Maps of the values that commute with maps of words and with a further factor
give comparisons of the values at a fixed point, on every prestack over the spaces.

## Main results

* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.map_atPoint`: maps of spaces at a fixed point.
* `SatakeTheory.MainEquivalence.BundleRead.WordModules.nonempty_isoAlong`: the comparisons.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  SatakeTheory.CoarseFunctor InfinityCat MonoidalCategory
open DerivedGeometry hiding moduleObject
open MainEquivalence (LabelWord)

namespace SatakeTheory.MainEquivalence

section Functors

variable {𝒮 𝒮₁ 𝒮' 𝒮₁' 𝒬 𝒬₁ 𝒬' 𝒬₁' 𝒴 𝒴₁ : Type*} [Category* 𝒮] [Category* 𝒮₁] [Category* 𝒮']
  [Category* 𝒮₁'] [Category* 𝒬] [Category* 𝒬₁] [Category* 𝒬'] [Category* 𝒬₁'] [Category* 𝒴]
  [Category* 𝒴₁] {q : 𝒮 ⥤ 𝒮₁} {q' : 𝒮' ⥤ 𝒮₁'} {R : 𝒮 ⥤ 𝒮'} {R₁ : 𝒮₁ ⥤ 𝒮₁'} {p : 𝒮 ⥤ 𝒬}
  {p₁ : 𝒮₁ ⥤ 𝒬₁} {p' : 𝒮' ⥤ 𝒬'} {p₁' : 𝒮₁' ⥤ 𝒬₁'} {z : 𝒬 ⥤ 𝒴} {z₁ : 𝒬₁ ⥤ 𝒴₁} {z' : 𝒬' ⥤ 𝒴}
  {z₁' : 𝒬₁' ⥤ 𝒴₁} {l : 𝒬 ⥤ 𝒬₁} {l' : 𝒬' ⥤ 𝒬₁'} {t : 𝒴 ⥤ 𝒴₁}

variable {𝒞 𝒩 ℳ ℳ₁ ℳ' ℳ₁' : Type*} [Category* 𝒞] [Category* 𝒩] [Category* ℳ] [Category* ℳ₁]
  [Category* ℳ'] [Category* ℳ₁'] {K : 𝒞 ⥤ ℳ} {K₁ : 𝒞 ⥤ ℳ₁} {K' : 𝒩 ⥤ ℳ'} {K₁' : 𝒩 ⥤ ℳ₁'}
  {I : ℳ ⥤ 𝒮} {I₁ : ℳ₁ ⥤ 𝒮₁} {I' : ℳ' ⥤ 𝒮'} {I₁' : ℳ₁' ⥤ 𝒮₁'} {U : 𝒞 ⥤ 𝒬} {U₁ : 𝒞 ⥤ 𝒬₁}
  {U' : 𝒩 ⥤ 𝒬'} {U₁' : 𝒩 ⥤ 𝒬₁'}

/-- The image of a map under functors `p'` and `z'`, as a map between values of functors `U'` and
`U` that are composites. -/
private def movedMap (e : R ⋙ p' ⋙ z' = p ⋙ z) (hU : U = (K ⋙ I) ⋙ p) (hU' : U' = (K' ⋙ I') ⋙ p')
    {T : 𝒞} {N : 𝒩} (m : I'.obj (K'.obj N) ⟶ R.obj (I.obj (K.obj T))) :
    z'.obj (U'.obj N) ⟶ z.obj (U.obj T) :=
  z'.map (eqToHom (Functor.congr_obj hU' N) ≫ p'.map m) ≫
    eqToHom ((Functor.congr_obj e _).trans (congrArg z.obj (Functor.congr_obj hU T).symm))

private theorem isIso_movedMap {𝒯 : Type*} [Category* 𝒯] {R₀ : 𝒮' ⥤ 𝒯} {p₀ : 𝒯 ⥤ 𝒴}
    (e : R ⋙ p' ⋙ z' = p ⋙ z) (hU : U = (K ⋙ I) ⋙ p) (hU' : U' = (K' ⋙ I') ⋙ p')
    (h₀ : R₀ ⋙ p₀ = p' ⋙ z') {T : 𝒞} {N : 𝒩}
    {m : I'.obj (K'.obj N) ⟶ R.obj (I.obj (K.obj T))} (hm : IsIso (R₀.map m)) :
    IsIso (movedMap e hU hU' m) := by
  have h₁ : IsIso ((p' ⋙ z').map m) := h₀ ▸ inferInstanceAs (IsIso (p₀.map (R₀.map m)))
  have h₂ : IsIso (z'.map (p'.map m)) := h₁
  rw [movedMap, Functor.map_comp]
  infer_instance

private theorem movedMap_naturality (e : R ⋙ p' ⋙ z' = p ⋙ z) (hU : U = (K ⋙ I) ⋙ p)
    (hU' : U' = (K' ⋙ I') ⋙ p') {T T' : 𝒞} {N N' : 𝒩} {f : T ⟶ T'} {n : N ⟶ N'}
    {m : I'.obj (K'.obj N) ⟶ R.obj (I.obj (K.obj T))}
    {m' : I'.obj (K'.obj N') ⟶ R.obj (I.obj (K.obj T'))}
    (hm : I'.map (K'.map n) ≫ m' = m ≫ R.map (I.map (K.map f))) :
    z'.map (U'.map n) ≫ movedMap e hU hU' m' = movedMap e hU hU' m ≫ z.map (U.map f) := by
  subst hU hU'
  have h₁ := congrArg (fun f => z'.map (p'.map f)) hm
  have h₂ := Functor.congr_hom e (I.map (K.map f))
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂
  simp [movedMap, reassoc_of% h₁, h₂]

private theorem movedMap_square (h : R ⋙ q' = q ⋙ R₁) (e : R ⋙ p' ⋙ z' = p ⋙ z)
    (e₁ : R₁ ⋙ p₁' ⋙ z₁' = p₁ ⋙ z₁) (w : z ⋙ t = l ⋙ z₁) (w' : z' ⋙ t = l' ⋙ z₁')
    (a : p ⋙ l = q ⋙ p₁) (a' : p' ⋙ l' = q' ⋙ p₁') (hU : U = (K ⋙ I) ⋙ p)
    (hU₁ : U₁ = (K₁ ⋙ I₁) ⋙ p₁) (hU' : U' = (K' ⋙ I') ⋙ p') (hU₁' : U₁' = (K₁' ⋙ I₁') ⋙ p₁')
    {T : 𝒞} {N : 𝒩} {m : I'.obj (K'.obj N) ⟶ R.obj (I.obj (K.obj T))}
    {m₁ : I₁'.obj (K₁'.obj N) ⟶ R₁.obj (I₁.obj (K₁.obj T))}
    {γ : (K ⋙ I) ⋙ q ⟶ K₁ ⋙ I₁} {γ' : (K' ⋙ I') ⋙ q' ⟶ K₁' ⋙ I₁'}
    {g : q.obj (I.obj (K.obj T)) ⟶ I₁.obj (K₁.obj T)} (hγ : γ.app T = g)
    {g' : q'.obj (I'.obj (K'.obj N)) ⟶ I₁'.obj (K₁'.obj N)} (hγ' : γ'.app N = g')
    (hm : g' ≫ m₁ = squareArrow h m ≫ R₁.map g) {v : U ⋙ l ⟶ U₁} {v' : U' ⋙ l' ⟶ U₁'}
    (hv : HEq (v.app T) (eqToHom (obj_obj_eq a ((K ⋙ I).obj T)) ≫ p₁.map (γ.app T)))
    (hv' : HEq (v'.app N) (eqToHom (obj_obj_eq a' ((K' ⋙ I').obj N)) ≫ p₁'.map (γ'.app N))) :
    squareArrow w' (𝟙 _) ≫ z₁'.map (v'.app N) ≫ movedMap e₁ hU₁ hU₁' m₁ =
      squareArrow w (movedMap e hU hU' m) ≫ z₁.map (v.app T) := by
  subst hU hU₁ hU' hU₁' hγ hγ'
  rw [eq_of_heq hv, eq_of_heq hv']
  have h₁ := congrArg (fun f => z₁'.map (p₁'.map f)) hm
  have h₂ := Functor.congr_hom e₁ (γ.app T)
  have h₃ := Functor.congr_hom w' (p'.map m)
  have h₄ := congrArg (fun f => z₁'.map f) (Functor.congr_hom a' m)
  simp only [squareArrow, Functor.comp_map, Functor.map_comp, Category.assoc] at h₁ h₂ h₃ h₄
  simp [squareArrow, movedMap, eqToHom_map, reassoc_of% h₁, h₂, h₃, h₄]

private theorem movedMap_step {p₁ : 𝒮 ⥤ 𝒬₁} {p₁' : 𝒮' ⥤ 𝒬₁'} {K₁ : 𝒞 ⥤ ℳ} {K₁' : 𝒩 ⥤ ℳ'}
    (e : R ⋙ p' ⋙ z' = p ⋙ z) (e₁ : R ⋙ p₁' ⋙ z₁' = p₁ ⋙ z₁) (w : z ⋙ t = l ⋙ z₁)
    (w' : z' ⋙ t = l' ⋙ z₁') (a : p ⋙ l = 𝟭 _ ⋙ p₁) (a' : p' ⋙ l' = 𝟭 _ ⋙ p₁')
    (hU : U = (K ⋙ I) ⋙ p) (hU₁ : U₁ = (K₁ ⋙ I) ⋙ p₁) (hU' : U' = (K' ⋙ I') ⋙ p')
    (hU₁' : U₁' = (K₁' ⋙ I') ⋙ p₁') {W : 𝒞 ⥤ 𝒞} {Λ : 𝒩 ⥤ 𝒩} {J J₁ : 𝒞 ⥤ 𝒩}
    {τ : J ⋙ Λ ⟶ W ⋙ J₁} {σ : K ⟶ W ⋙ K₁} {σ' : K' ⟶ Λ ⋙ K₁'} {T : 𝒞}
    {m : I'.obj (K'.obj (J.obj T)) ⟶ R.obj (I.obj (K.obj T))}
    {m₁ : I'.obj (K₁'.obj (J₁.obj (W.obj T))) ⟶ R.obj (I.obj (K₁.obj (W.obj T)))}
    (hm : I'.map (σ'.app (J.obj T) ≫ K₁'.map (τ.app T)) ≫ m₁ = m ≫ R.map (I.map (σ.app T)))
    {v : U ⋙ l ⟶ W ⋙ U₁} {v' : U' ⋙ l' ⟶ Λ ⋙ U₁'}
    (hv : HEq (v.app T) (eqToHom (obj_obj_eq a ((K ⋙ I).obj T)) ≫
      p₁.map ((Functor.whiskerRight σ I).app T)))
    (hv' : HEq (v'.app (J.obj T)) (eqToHom (obj_obj_eq a' ((K' ⋙ I').obj (J.obj T))) ≫
      p₁'.map ((Functor.whiskerRight σ' I').app (J.obj T)))) :
    squareArrow w' (𝟙 _) ≫ z₁'.map (v'.app (J.obj T)) ≫ z₁'.map (U₁'.map (τ.app T)) ≫
        movedMap e₁ hU₁ hU₁' m₁ =
      squareArrow w (movedMap e hU hU' m) ≫ z₁.map (v.app T) := by
  subst hU hU₁ hU' hU₁'
  rw [eq_of_heq hv, eq_of_heq hv']
  have h₁ := congrArg (fun f => z₁'.map (p₁'.map f)) hm
  have h₂ := Functor.congr_hom e₁ (I.map (σ.app T))
  have h₃ := Functor.congr_hom w' (p'.map m)
  have h₄ := congrArg (fun f => z₁'.map f) (Functor.congr_hom a' m)
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc, Functor.id_map] at h₁ h₂ h₃ h₄
  simp [squareArrow, movedMap, eqToHom_map, reassoc_of% h₁, h₂, h₃, h₄]

end Functors

namespace PointedSpaces.Splitting

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S S' : PointedSpaces X}
  {G H : Prestack k} (s : S.Splitting G) (s' : S'.Splitting H) {r : H ⟶ G}
  {F : ∀ n, S'.space n ⟶ S.space n}

include s in
/-- Maps to a space with points are equal if their compositions with `base` and `tuple` are. -/
theorem hom_ext {Y : Prestack k} {n : ℕ} {f g : Y ⟶ S.space n}
    (h : f ≫ s.base n = g ≫ s.base n) (h' : f ≫ S.tuple n = g ≫ S.tuple n) : f = g := by
  have := s.isIso_lift n
  rw [← cancel_mono (prod.lift (s.base n) (S.tuple n))]
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.lift_fst, h]
  · rw [Category.assoc, Category.assoc, prod.lift_snd, h']

variable (hF : ∀ n, F n ≫ s.base n = s'.base n ≫ r) (hF' : ∀ n, F n ≫ S.tuple n = S'.tuple n)

include s s' hF hF'

/-- Maps of spaces with points commute with maps of labels. -/
theorem relabel_map {m n : ℕ} (q : Fin m → Fin n) : F n ≫ S.relabel q = S'.relabel q ≫ F m := by
  refine s.hom_ext ?_ ?_
  · rw [Category.assoc, s.relabel_base, hF, Category.assoc, hF, ← Category.assoc, s'.relabel_base]
  · rw [Category.assoc, S.relabel_tuple, ← Category.assoc, hF', Category.assoc, hF',
      S'.relabel_tuple]

/-- Maps of spaces with points at the tuples that begin with a fixed point. -/
theorem map_atPoint (x : Prestack.point k ⟶ schemeDeRham X) (n : ℕ) :
    prod.map r (𝟙 _) ≫ s.atPoint x n = s'.atPoint x n ≫ F (n + 1) := by
  refine s.hom_ext ?_ ?_
  · rw [Category.assoc, s.atPoint_base, prod.map_fst, Category.assoc, hF, ← Category.assoc,
      s'.atPoint_base]
  · rw [Category.assoc, s.atPoint_tuple, ← Category.assoc, prod.map_snd, Category.comp_id,
      Category.assoc, hF', s'.atPoint_tuple]

theorem pull_relabel [CharZero k] {m n : ℕ} (q : Fin m → Fin n) :
    colourPullback (F m) ⋙ S'.pullSheaves q = S.pullSheaves q ⋙ colourPullback (F n) :=
  (colourPullback_of_comp (s.relabel_map s' hF hF' q).symm).trans (colourPullback_of_comp rfl).symm

theorem pull_atPoint [CharZero k] (x : Prestack.point k ⟶ schemeDeRham X) {Y : Prestack k}
    (j : Y ⟶ H) (n : ℕ) :
    colourPullback (F (n + 1)) ⋙ colourPullback (s'.atPoint x n) ⋙
        colourPullback (prod.map j (𝟙 (pointTuples X n))) =
      colourPullback (s.atPoint x n) ⋙ colourPullback (prod.map (j ≫ r) (𝟙 _)) := by
  rw [colourPullback_of_comp (σ := prod.map j (𝟙 _)) rfl, colourPullback_of_comp rfl,
    colourPullback_of_comp rfl, Category.assoc, ← s.map_atPoint s' hF hF', ← Category.assoc,
    prod.map_map, Category.comp_id]

end PointedSpaces.Splitting

namespace BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S S' : PointedSpaces X} {𝒴 𝒴' : Type*} [Category* 𝒴] [Category* 𝒴']
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {P' : 𝒴' ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ ℰ' ℳ' : ℕ → Type*} [∀ n, Category* (ℰ n)] [∀ n, Category* (ℰ' n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {Z' : ∀ n, ℰ' n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  [∀ n, Category* (ℳ' n)] {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)}
  {I' : ∀ n, ℳ' n ⥤ sheafColours (S'.space n)} {T : BundleRead S P Z I}
  {T' : BundleRead S' P' Z' I'} {𝒱 𝒞 𝒩 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞]
  [Category* 𝒩] {x : Prestack.point k ⟶ schemeDeRham X} {V : 𝒱} {W' : 𝒞 ⥤ 𝒞} {Λ' : 𝒩 ⥤ 𝒩}
  (D : T.WordModules x V W') (D' : T'.WordModules x V Λ') {G H : Prestack k} (s : S.Splitting G)
  (s' : S'.Splitting H) {r : H ⟶ G} {F : ∀ n, S'.space n ⟶ S.space n}
  (hF : ∀ n, F n ≫ s.base n = s'.base n ≫ r) (hF' : ∀ n, F n ≫ S.tuple n = S'.tuple n)
  (J : ℕ → 𝒞 ⥤ 𝒩) (τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d) (E : ℕ → LabelWord x 𝒱 → Prop)

/-- **Comparisons of the sheaves of words** along functors `J d`, for the words with `E d a`. -/
structure WordModules.Along where
  /-- The maps of sheaves. -/
  app {d : ℕ} {a : LabelWord x 𝒱} (_ : E d a) (A : 𝒞) :
    (I' (a.length + 1)).obj ((D'.obj a).obj ((J d).obj A)) ⟶
      (colourPullback (F (a.length + 1))).obj ((I (a.length + 1)).obj ((D.obj a).obj A))
  naturality {d : ℕ} {a : LabelWord x 𝒱} (h : E d a) {A B : 𝒞} (f : A ⟶ B) :
    (I' (a.length + 1)).map ((D'.obj a).map ((J d).map f)) ≫ app h B =
      app h A ≫ (colourPullback _).map ((I (a.length + 1)).map ((D.obj a).map f))
  map_app {d : ℕ} {a b : LabelWord x 𝒱} (h : E d a) (h' : E d b) (i : a.Hom b) (A : 𝒞) :
    sheafHom (D'.isHomLift_map i ((J d).obj A)) ≫ app h A =
      squareArrow (s.pull_relabel s' hF hF' i.labelMap) (app h' A) ≫
        (colourPullback (F (a.length + 1))).map (sheafHom (D.isHomLift_map i A))
  step_app {d : ℕ} {a : LabelWord x 𝒱} (h : E d a) (h' : E (d + 1) ((LabelWord.mul V).obj a))
    (A : 𝒞) : (I' (a.length + 1)).map ((D'.step a).app ((J (d + 1)).obj A) ≫
        (D'.obj a).map ((τ d).app A)) ≫ app h (W'.obj A) =
      app h' A ≫ (colourPullback _).map ((I (a.length + 1)).map ((D.step a).app A))

/-- The values of the words on the second spaces. -/
private abbrev WordModules.others : (D.values s).Others Λ' H :=
  ⟨(D'.values s').value, (D'.values s').valueMap, (D'.values s').stepValue⟩

variable {D D' s s' hF hF' J τ E}

namespace WordModules

private theorem values_value (a : LabelWord x 𝒱) : (D.values s).value a =
    (D.obj a ⋙ I (a.length + 1)) ⋙ colourPullback (s.atPoint x a.length) := rfl

private theorem others_value (a : LabelWord x 𝒱) : (others D D' s s').value a =
    (D'.obj a ⋙ I' (a.length + 1)) ⋙ colourPullback (s'.atPoint x a.length) := rfl

private theorem heq_map {𝒮 : Type*} [Category* 𝒮] {W W₁ : Prestack k} (hW : W = W₁)
    {p : 𝒮 ⥤ sheafColours W} {p₁ : 𝒮 ⥤ sheafColours W₁} (hp : HEq p p₁) {M N : 𝒮} (g : M ⟶ N)
    {B : sheafColours W} {B₁ : sheafColours W₁} (h : B = p.obj M) (h₁ : B₁ = p₁.obj M) :
    HEq (eqToHom h ≫ p.map g) (eqToHom h₁ ≫ p₁.map g) := by
  subst hW
  obtain rfl := eq_of_heq hp
  subst h h₁
  rfl

private theorem comp_heq {Y₁ Y₂ : Prestack k} (hY : Y₁ = Y₂) {A B C : sheafColours Y₁}
    {A' B' C' : sheafColours Y₂} (hA : HEq A A') (hB : HEq B B') (hC : HEq C C') {f : A ⟶ B}
    {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hY
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private theorem stepValue_app (a : LabelWord x 𝒱) (T : 𝒞) :
    HEq (((D.values s).stepValue a).app T)
      (eqToHom (obj_obj_eq (s.colourPullback_atPoint_id a.length)
        ((D.obj ((LabelWord.mul V).obj a) ⋙ I (a.length + 1)).obj T)) ≫
        (colourPullback (s.atPoint x a.length)).map
          ((Functor.whiskerRight (D.step a) (I (a.length + 1))).app T)) :=
  HEq.rfl

private theorem others_stepValue_app (a : LabelWord x 𝒱) (T : 𝒩) :
    HEq (((others D D' s s').stepValue a).app T)
      (eqToHom (obj_obj_eq (s'.colourPullback_atPoint_id a.length)
        ((D'.obj ((LabelWord.mul V).obj a) ⋙ I' (a.length + 1)).obj T)) ≫
        (colourPullback (s'.atPoint x a.length)).map
          ((Functor.whiskerRight (D'.step a) (I' (a.length + 1))).app T)) :=
  HEq.rfl

private theorem valueMap_app {a b : LabelWord x 𝒱} (i : a ⟶ b) (T : 𝒞) :
    HEq (((D.values s).valueMap i).app T)
      (eqToHom (obj_obj_eq (s.colourPullback_atPoint i) ((D.obj b ⋙ I (b.length + 1)).obj T)) ≫
        (colourPullback (s.atPoint x a.length)).map ((sheafTrans (D.isHomLift_map i)).app T)) :=
  HEq.rfl

private theorem others_valueMap_app {a b : LabelWord x 𝒱} (i : a ⟶ b) (T : 𝒩) :
    HEq (((others D D' s s').valueMap i).app T)
      (eqToHom (obj_obj_eq (s'.colourPullback_atPoint i) ((D'.obj b ⋙ I' (b.length + 1)).obj T)) ≫
        (colourPullback (s'.atPoint x a.length)).map ((sheafTrans (D'.isHomLift_map i)).app T)) :=
  HEq.rfl

variable (c : WordModules.Along D D' s s' hF hF' J τ E) {Y : Prestack k} (j : Y ⟶ H)

/-- The comparison at a fixed point, on a prestack over the second space. -/
private def Along.appAt ⦃d : ℕ⦄ ⦃a : LabelWord x 𝒱⦄ (h : E d a) (A : 𝒞) :
    (colourPullback (prod.map j (𝟙 ((D.values s).tuples a)))).obj
      (((others D D' s s').value a).obj ((J d).obj A)) ⟶
      (colourPullback (prod.map (j ≫ r) (𝟙 _))).obj (((D.values s).value a).obj A) :=
  movedMap (𝒬 := sheafColours (prod G ((D.values s).tuples a)))
    (𝒬' := sheafColours (prod H ((D.values s).tuples a)))
    (p := colourPullback (s.atPoint x a.length)) (p' := colourPullback (s'.atPoint x a.length))
    (z := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples a))))
    (z' := colourPullback (prod.map j (𝟙 ((D.values s).tuples a))))
    (s.pull_atPoint s' hF hF' x j a.length) (values_value a) (others_value a) (c.app h A)

private theorem Along.appAt_mul {d : ℕ} {a : LabelWord x 𝒱}
    (h : E d ((LabelWord.mul V).obj a)) (A : 𝒞) :
    c.appAt j h A = movedMap (𝒮 := sheafColours (S.space (a.length + 1)))
      (𝒮' := sheafColours (S'.space (a.length + 1)))
      (𝒬 := sheafColours (prod G ((D.values s).tuples ((LabelWord.mul V).obj a))))
      (𝒬' := sheafColours (prod H ((D.values s).tuples ((LabelWord.mul V).obj a))))
      (K := D.obj ((LabelWord.mul V).obj a)) (K' := D'.obj ((LabelWord.mul V).obj a))
      (I := I (a.length + 1)) (I' := I' (a.length + 1)) (R := colourPullback (F (a.length + 1)))
      (p := colourPullback (s.atPoint x a.length)) (p' := colourPullback (s'.atPoint x a.length))
      (z := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples ((LabelWord.mul V).obj a)))))
      (z' := colourPullback (prod.map j (𝟙 ((D.values s).tuples ((LabelWord.mul V).obj a)))))
      (s.pull_atPoint s' hF hF' x j a.length) (values_value _) (others_value _) (c.app h A) :=
  rfl

private theorem Along.step_app' {d : ℕ} {a : LabelWord x 𝒱} (h : E d a)
    (h' : E (d + 1) ((LabelWord.mul V).obj a)) (A : 𝒞)
    {m : (I' (a.length + 1)).obj ((D'.obj ((LabelWord.mul V).obj a)).obj ((J (d + 1)).obj A)) ⟶
      (colourPullback (F (a.length + 1))).obj ((I (a.length + 1)).obj
        ((D.obj ((LabelWord.mul V).obj a)).obj A))} (hm : HEq (c.app h' A) m) :
    (I' (a.length + 1)).map ((D'.step a).app ((J (d + 1)).obj A) ≫ (D'.obj a).map ((τ d).app A)) ≫
        c.app h (W'.obj A) =
      m ≫ (colourPullback (F (a.length + 1))).map ((I (a.length + 1)).map ((D.step a).app A)) :=
  eq_of_heq ((heq_of_eq (c.step_app h h' A)).trans
    (comp_heq rfl HEq.rfl HEq.rfl HEq.rfl hm HEq.rfl))

private theorem Along.step_appAt {d : ℕ} {a : LabelWord x 𝒱} (h : E d a)
    (h' : E (d + 1) ((LabelWord.mul V).obj a)) (T : 𝒞) :
    squareArrow (pullback_map_comm j ((D.values s).stepMap a)) (𝟙 _) ≫
        (colourPullback _).map (((others D D' s s').stepValue a).app ((J (d + 1)).obj T)) ≫
          (colourPullback _).map (((others D D' s s').value a).map ((τ d).app T)) ≫
            c.appAt j h (W'.obj T) =
      squareArrow (pullback_map_comm (j ≫ r) ((D.values s).stepMap a)) (c.appAt j h' T) ≫
        (colourPullback _).map (((D.values s).stepValue a).app T) := by
  rw [appAt_mul, appAt]
  exact movedMap_step (𝒮 := sheafColours (S.space (a.length + 1)))
    (𝒮' := sheafColours (S'.space (a.length + 1)))
    (𝒬 := sheafColours (prod G ((D.values s).tuples ((LabelWord.mul V).obj a))))
    (𝒬' := sheafColours (prod H ((D.values s).tuples ((LabelWord.mul V).obj a))))
    (𝒬₁ := sheafColours (prod G ((D.values s).tuples a)))
    (𝒬₁' := sheafColours (prod H ((D.values s).tuples a)))
    (K := D.obj ((LabelWord.mul V).obj a)) (K' := D'.obj ((LabelWord.mul V).obj a))
    (K₁ := D.obj a) (K₁' := D'.obj a) (I := I (a.length + 1)) (I' := I' (a.length + 1))
    (R := colourPullback (F (a.length + 1)))
    (p := colourPullback (s.atPoint x a.length)) (p' := colourPullback (s'.atPoint x a.length))
    (p₁ := colourPullback (s.atPoint x a.length)) (p₁' := colourPullback (s'.atPoint x a.length))
    (z := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples ((LabelWord.mul V).obj a)))))
    (z' := colourPullback (prod.map j (𝟙 ((D.values s).tuples ((LabelWord.mul V).obj a)))))
    (z₁ := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples a))))
    (z₁' := colourPullback (prod.map j (𝟙 ((D.values s).tuples a))))
    (l := colourPullback (prod.map (𝟙 G) ((D.values s).stepMap a)))
    (l' := colourPullback (prod.map (𝟙 H) ((D.values s).stepMap a)))
    (s.pull_atPoint s' hF hF' x j a.length) (s.pull_atPoint s' hF hF' x j a.length)
    (pullback_map_comm (j ≫ r) ((D.values s).stepMap a))
    (pullback_map_comm j ((D.values s).stepMap a)) (s.colourPullback_atPoint_id a.length)
    (s'.colourPullback_atPoint_id a.length) (values_value _) (values_value a) (others_value _)
    (others_value a) (τ := τ d) (σ := D.step a) (σ' := D'.step a) (c.step_app' h h' T HEq.rfl)
    ((stepValue_app a T).trans (heq_map rfl HEq.rfl _ _ _))
    ((others_stepValue_app a _).trans (heq_map rfl HEq.rfl _ _ _))

private theorem Along.map_appAt {d : ℕ} {a b : LabelWord x 𝒱} (h : E d a) (h' : E d b)
    (i : a ⟶ b) (T : 𝒞) :
    squareArrow (pullback_map_comm j ((D.values s).tuplesMap i)) (𝟙 _) ≫
        (colourPullback _).map (((others D D' s s').valueMap i).app ((J d).obj T)) ≫ c.appAt j h T =
      squareArrow (pullback_map_comm (j ≫ r) ((D.values s).tuplesMap i)) (c.appAt j h' T) ≫
        (colourPullback _).map (((D.values s).valueMap i).app T) := by
  rw [appAt, appAt]
  exact movedMap_square (𝒬 := sheafColours (prod G ((D.values s).tuples b)))
    (𝒬' := sheafColours (prod H ((D.values s).tuples b)))
    (𝒬₁ := sheafColours (prod G ((D.values s).tuples a)))
    (𝒬₁' := sheafColours (prod H ((D.values s).tuples a)))
    (q := S.pullSheaves i.labelMap) (q' := S'.pullSheaves i.labelMap)
    (p := colourPullback (s.atPoint x b.length)) (p' := colourPullback (s'.atPoint x b.length))
    (p₁ := colourPullback (s.atPoint x a.length)) (p₁' := colourPullback (s'.atPoint x a.length))
    (z := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples b))))
    (z' := colourPullback (prod.map j (𝟙 ((D.values s).tuples b))))
    (z₁ := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples a))))
    (z₁' := colourPullback (prod.map j (𝟙 ((D.values s).tuples a))))
    (l := colourPullback (prod.map (𝟙 G) ((D.values s).tuplesMap i)))
    (l' := colourPullback (prod.map (𝟙 H) ((D.values s).tuplesMap i)))
    (s.pull_relabel s' hF hF' i.labelMap) (s.pull_atPoint s' hF hF' x j b.length)
    (s.pull_atPoint s' hF hF' x j a.length)
    (pullback_map_comm (j ≫ r) ((D.values s).tuplesMap i))
    (pullback_map_comm j ((D.values s).tuplesMap i)) (s.colourPullback_atPoint i)
    (s'.colourPullback_atPoint i) (values_value b) (values_value a) (others_value b)
    (others_value a) (γ := sheafTrans (D.isHomLift_map i)) (γ' := sheafTrans (D'.isHomLift_map i))
    (g := sheafHom (D.isHomLift_map i T)) rfl
    (g' := sheafHom (D'.isHomLift_map i ((J d).obj T))) rfl (c.map_app h h' i T)
    ((valueMap_app i T).trans (heq_map rfl HEq.rfl _ _ _))
    ((others_valueMap_app i _).trans (heq_map rfl HEq.rfl _ _ _))

private theorem Along.naturality_appAt {d : ℕ} {a : LabelWord x 𝒱} (h : E d a) {T T' : 𝒞}
    (f : T ⟶ T') :
    (colourPullback _).map (((others D D' s s').value a).map ((J d).map f)) ≫ c.appAt j h T' =
      c.appAt j h T ≫ (colourPullback _).map (((D.values s).value a).map f) := by
  rw [appAt, appAt]
  exact movedMap_naturality _ (values_value a) (others_value a) (c.naturality h f)

/-- The comparisons at a fixed point. -/
private def Along.valuesAlong : (others D D' s s').Along J τ E j (j ≫ r) where
  app := (c.appAt j :)
  naturality := c.naturality_appAt j
  map_app := c.map_appAt j
  step_app := c.step_appAt j

private theorem Along.isIso_appAt {S₀ : PointedSpaces X} (s₀ : S₀.Splitting Y) {j : Y ⟶ H}
    {F₀ : ∀ n, S₀.space n ⟶ S'.space n} (hF₀ : ∀ n, F₀ n ≫ s'.base n = s₀.base n ≫ j)
    (hF₀' : ∀ n, F₀ n ≫ S'.tuple n = S₀.tuple n) {d : ℕ} {a : LabelWord x 𝒱} (h : E d a) {A : 𝒞}
    (hc : IsIso ((colourPullback (F₀ (a.length + 1))).map (c.app h A))) :
    IsIso (c.appAt j h A) := by
  rw [appAt]
  exact isIso_movedMap (𝒬 := sheafColours (prod G ((D.values s).tuples a)))
    (𝒬' := sheafColours (prod H ((D.values s).tuples a)))
    (p := colourPullback (s.atPoint x a.length)) (p' := colourPullback (s'.atPoint x a.length))
    (z := colourPullback (prod.map (j ≫ r) (𝟙 ((D.values s).tuples a))))
    (z' := colourPullback (prod.map j (𝟙 ((D.values s).tuples a))))
    (s.pull_atPoint s' hF hF' x j a.length) (values_value a) (others_value a)
    ((colourPullback_of_comp (s'.map_atPoint s₀ hF₀ hF₀' x a.length).symm).trans
      (colourPullback_of_comp rfl).symm) hc

end WordModules

/-- **They give natural bijections** of the maps from words on a prestack over the spaces where they
are isomorphisms. -/
theorem WordModules.Along.nonempty_isoAlong (c : WordModules.Along D D' s s' hF hF' J τ E)
    {Y : Prestack k} {S₀ : PointedSpaces X} (s₀ : S₀.Splitting Y) {j : Y ⟶ H}
    {F₀ : ∀ n, S₀.space n ⟶ S'.space n} (hF₀ : ∀ n, F₀ n ≫ s'.base n = s₀.base n ≫ j)
    (hF₀' : ∀ n, F₀ n ≫ S'.tuple n = S₀.tuple n) {𝒪 : ℕ → ObjectProperty 𝒞}
    (hc : ∀ {d : ℕ} {a : LabelWord x 𝒱} (h : E d a) {A : 𝒞}, 𝒪 d A →
      IsIso ((colourPullback (F₀ (a.length + 1))).map (c.app h A))) (M : sheafColours Y) :
    Nonempty (WordMaps.IsoAlong ((D.values s).maps (j ≫ r) M) ((D'.values s').maps j M) J τ 𝒪 E) :=
  ⟨(c.valuesAlong j).isoAlong (fun h _ hA => c.isIso_appAt s₀ hF₀ hF₀' h (hc h hA)) M⟩

end BundleRead

end SatakeTheory.MainEquivalence

end
