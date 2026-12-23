import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Subcategory
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Words
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Words

/-!
# Pure words in a tensor product of two lowest representations

In a sum of the two actions on linear presheaves between modules of cyclotomic quotients, the pure
block of an upward word is seen on generators and that of a downward word on restricted modules. A
dot or crossing, or its mate, at a place of the word acts on these by a dot or crossing of the
cyclotomic quotient of its factor.

## Main definitions

* `Canon.KLR.Cyclotomic.upIncl`, `Canon.KLR.Cyclotomic.downIncl`: the two blocks at an argument.
* `Canon.KLR.Cyclotomic.readBack`: an element of a word read backwards as an element of the module.

## Main statements

* `Canon.KLR.Cyclotomic.upIncl_dot`, `Canon.KLR.Cyclotomic.upIncl_cross`
* `Canon.KLR.Cyclotomic.downIncl_mateDot`, `Canon.KLR.Cyclotomic.downIncl_mateCross`
-/

noncomputable section

open CategoryTheory Opposite
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra SignedIndex TwoKacMoody TwoKacMoody.Action

namespace Cyclotomic

open scoped Classical

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [CommRing k]
  {P : KLRParameters D k} {a₁ a₂ : I → Polynomial k}
  {Pr₁ : ObjectProperty (Modules P a₁)} {h₁ : ∀ s M, Pr₁ M → Pr₁ (((lowestAction P a₁).G s).obj M)}
  {Pr₂ : ObjectProperty (Modules P a₂)} {h₂ : ∀ s M, Pr₂ M → Pr₂ (((lowestAction P a₂).G s).obj M)}

/-- The action on the families with a property that it keeps. -/
abbrev subAction {a : I → Polynomial k} {Pr : ObjectProperty (Modules P a)}
    (h : ∀ s M, Pr M → Pr (((lowestAction P a).G s).obj M)) :
    TwoKacMoody.Action k Pr.FullSubcategory I :=
  (lowestAction P a).onSubcategory Pr h

variable (Pr₁ Pr₂) in
/-- The linear presheaves between the two kinds of families. -/
abbrev Presheaves : Type _ := LinearPresheaf k Pr₂.FullSubcategory Pr₁.FullSubcategory

variable (h₁ Pr₂) in
/-- The action on the values of these presheaves. -/
abbrev onValues : TwoKacMoody.Action k (Presheaves Pr₁ Pr₂) I :=
  postAction Pr₂.FullSubcategory (subAction h₁)

variable (Pr₁ h₂) in
/-- The action on their arguments. -/
abbrev onArguments : TwoKacMoody.Action k (Presheaves Pr₁ Pr₂) I :=
  preAction Pr₁.FullSubcategory (subAction h₂)

/-- The value at an argument as a family of modules. -/
def valueAt (Y : Pr₂.FullSubcategory) : Presheaves Pr₁ Pr₂ ⥤ Modules P a₁ :=
  LinearPresheaf.eval k Pr₂.FullSubcategory Pr₁.FullSubcategory Y ⋙ Pr₁.ι

instance (Y : Pr₂.FullSubcategory) : (valueAt (Pr₁ := Pr₁) Y).Additive :=
  inferInstanceAs
    (LinearPresheaf.eval k Pr₂.FullSubcategory Pr₁.FullSubcategory Y ⋙ Pr₁.ι).Additive

instance (Y : Pr₂.FullSubcategory) : (valueAt (Pr₁ := Pr₁) Y).Linear k :=
  inferInstanceAs
    ((LinearPresheaf.eval k Pr₂.FullSubcategory Pr₁.FullSubcategory Y ⋙ Pr₁.ι).Linear k)

variable (h₁) in
lemma valueAt_postPath : ∀ (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂)
    (Y : Pr₂.FullSubcategory),
    (valueAt Y).obj ((onValues h₁ Pr₂).pathObj w N) =
      (lowestAction P a₁).pathObj w ((valueAt Y).obj N)
  | [], _, _ => rfl
  | s :: w, N, Y => congrArg ((lowestAction P a₁).G s).obj (valueAt_postPath w N Y)

variable (h₁) in
lemma valueAt_postPath_map : ∀ (w : SignedSequence I) {N N' : Presheaves Pr₁ Pr₂} (f : N ⟶ N')
    (Y : Pr₂.FullSubcategory),
    (valueAt Y).map ((onValues h₁ Pr₂).pathMap w f) = eqToHom (valueAt_postPath h₁ w N Y) ≫
      (lowestAction P a₁).pathMap w ((valueAt Y).map f) ≫
        eqToHom (valueAt_postPath h₁ w N' Y).symm
  | [], _, _, _, _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | s :: w, _, _, f, Y => by
    refine (congrArg ((lowestAction P a₁).G s).map (valueAt_postPath_map w f Y)).trans ?_
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl

/-- The module reached backwards along a word of restrictions. -/
lemma backObj_obj : ∀ (q : List I) (Y : Pr₂.FullSubcategory),
    ((subAction h₂).backObj (q.map neg) Y).obj = downObj q Y.obj
  | [], _ => rfl
  | _ :: q, _ => backObj_obj q _

lemma backMap_hom : ∀ (q : List I) {Y Y' : Pr₂.FullSubcategory} (g : Y ⟶ Y'),
    ((subAction h₂).backMap (q.map neg) g).hom =
      eqToHom (backObj_obj q Y) ≫ downMap q g.hom ≫ eqToHom (backObj_obj q Y').symm
  | [], _, _, _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | i :: q, _, _, g => backMap_hom q ((subAction h₂).G (neg i) |>.map g)

/-- An element of a word of restrictions read backwards as an element of the module. -/
def readBack (q : List I) (Y : Pr₂.FullSubcategory) (n : ℕ) :
    ((subAction h₂).backObj (q.map neg) Y).obj 0 →+ Y.obj n :=
  (readDown q Y.obj n).comp ((eqToHom (backObj_obj q Y)) 0).hom.toAddMonoidHom

/-- A map of arguments on the values. -/
def valueMap (N : Presheaves Pr₁ Pr₂) {Y Y' : Pr₂.FullSubcategory} (g : Y' ⟶ Y) :
    (valueAt Y).obj N ⟶ (valueAt Y').obj N :=
  (N.obj.map g.op).hom

lemma valueMap_comp (N : Presheaves Pr₁ Pr₂) {Y Y' Y'' : Pr₂.FullSubcategory} (g : Y' ⟶ Y)
    (g' : Y'' ⟶ Y') :
    valueMap N g ≫ valueMap N g' = valueMap N (g' ≫ g) :=
  congrArg InducedCategory.Hom.hom (N.map_op_comp g' g)

lemma valueMap_eqToHom (N : Presheaves Pr₁ Pr₂) {Y Y' : Pr₂.FullSubcategory} (e : Y' = Y) :
    valueMap N (eqToHom e) = eqToHom (congrArg (fun Z => (valueAt Z).obj N) e.symm) := by
  subst e
  exact congrArg InducedCategory.Hom.hom (N.obj.map_id _)

lemma valueAt_prePath (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory) :
    (valueAt Y).obj ((onArguments Pr₁ h₂).pathObj w N) = (valueAt
        ((subAction h₂).backObj w Y)).obj N :=
  congrArg ObjectProperty.FullSubcategory.obj (prePath_obj Pr₁.FullSubcategory (subAction h₂) w N Y)

lemma valueAt_prePath_map : ∀ (w : SignedSequence I) {N N' : Presheaves Pr₁ Pr₂} (f : N ⟶ N')
    (Y : Pr₂.FullSubcategory),
    (valueAt Y).map ((onArguments Pr₁ h₂).pathMap w f) = eqToHom (valueAt_prePath w N Y) ≫
      (valueAt ((subAction h₂).backObj w Y)).map f ≫ eqToHom (valueAt_prePath w N' Y).symm
  | [], _, _, _, _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | s :: w, _, _, f, Y => valueAt_prePath_map w f (((subAction h₂).G s).obj Y)

lemma valueMap_prePath : ∀ (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂)
    {Y Y' : Pr₂.FullSubcategory} (g : Y' ⟶ Y),
    valueMap ((onArguments Pr₁ h₂).pathObj w N) g = eqToHom (valueAt_prePath w N Y) ≫
      valueMap N ((subAction h₂).backMap w g) ≫ eqToHom (valueAt_prePath w N Y').symm
  | [], _, _, _, _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | s :: w, N, _, _, g => valueMap_prePath w N (((subAction h₂).G s).map g)

/-! ### The two blocks -/

variable {S : TwoKacMoody.Action k (Presheaves Pr₁ Pr₂) I}
  {X : MixedCrossings (onValues h₁ Pr₂) (onArguments Pr₁ h₂)}
  (T : Blocks X S)

/-- The upward block at an argument. -/
def upIncl (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory) :
    (lowestAction P a₁).pathObj w ((valueAt Y).obj N) ⟶ (valueAt Y).obj (S.pathObj w N) :=
  eqToHom (valueAt_postPath h₁ w N Y).symm ≫ (valueAt Y).map (T.inclPath w N)

/-- The downward block at an argument. -/
def downIncl (w : SignedSequence I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory) :
    (valueAt ((subAction h₂).backObj w Y)).obj N ⟶ (valueAt Y).obj (S.pathObj w N) :=
  eqToHom (valueAt_prePath w N Y).symm ≫ (valueAt Y).map (T.symm.inclPath w N)

/-- The upward block is natural. -/
lemma upIncl_naturality (w : SignedSequence I) {N N' : Presheaves Pr₁ Pr₂} (f : N ⟶ N')
    (Y : Pr₂.FullSubcategory) :
    (lowestAction P a₁).pathMap w ((valueAt Y).map f) ≫ upIncl T w N' Y =
      upIncl T w N Y ≫ (valueAt Y).map (S.pathMap w f) := by
  rw [upIncl, upIncl, Category.assoc, ← Functor.map_comp, ← T.inclPath_naturality,
    Functor.map_comp, valueAt_postPath_map h₁]
  simp

/-- A map at a place of an upward word acts on the block as it does there. -/
lemma upIncl_slice (l r : List I) {m m' : List I} (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory)
    {g : ∀ W : Presheaves Pr₁ Pr₂, (onValues h₁ Pr₂).pathObj (m.map pos) W ⟶
      (onValues h₁ Pr₂).pathObj (m'.map pos) W}
    (hg : ∀ {W W' : Presheaves Pr₁ Pr₂} (f : W ⟶ W'), (onValues h₁ Pr₂).pathMap (m.map pos) f
        ≫ g W' =
      g W ≫ (onValues h₁ Pr₂).pathMap (m'.map pos) f)
    {g₀ : ∀ W : Modules P a₁, (lowestAction P a₁).pathObj (m.map pos) W ⟶
      (lowestAction P a₁).pathObj (m'.map pos) W}
    (hg₀ : ∀ W : Presheaves Pr₁ Pr₂, (valueAt Y).map (g W) = eqToHom (valueAt_postPath h₁
        (m.map pos) W Y) ≫
      g₀ ((valueAt Y).obj W) ≫ eqToHom (valueAt_postPath h₁ (m'.map pos) W Y).symm)
    {f : S.pathObj (m.map pos) (S.pathObj (r.map pos) N) ⟶
      S.pathObj (m'.map pos) (S.pathObj (r.map pos) N)}
    (hf : T.inclPath (m.map pos) (S.pathObj (r.map pos) N) ≫ f =
      g (S.pathObj (r.map pos) N) ≫ T.inclPath (m'.map pos) (S.pathObj (r.map pos) N))
    {c : ∀ n, CyclotomicAlgebra P n a₁}
    (hc : ∀ W : Modules P a₁, ∀ (e₁ : (lowestAction P a₁).pathObj ((m ++ r).map pos) W =
        (lowestAction P a₁).pathObj (m.map pos) ((lowestAction P a₁).pathObj (r.map pos) W))
      (e₂ : (lowestAction P a₁).pathObj (m'.map pos) ((lowestAction P a₁).pathObj (r.map pos) W) =
        (lowestAction P a₁).pathObj ((m' ++ r).map pos) W),
      ActsOnGen (m ++ r) (m' ++ r) W c
        (eqToHom e₁ ≫ g₀ ((lowestAction P a₁).pathObj (r.map pos) W) ≫ eqToHom e₂))
    (hmm : m.length = m'.length)
    (hadd : ∀ n, m.length + r.length ≤ n → addStrandQuot P n a₁ (c n) = c (n + 1))
    {w w' : List I} (hw : w = l ++ m ++ r) (hw' : w' = l ++ m' ++ r)
    (e₁ : S.pathObj (w.map pos) N =
      S.pathObj (l.map pos) (S.pathObj (m.map pos) (S.pathObj (r.map pos) N)))
    (e₂ : S.pathObj (l.map pos) (S.pathObj (m'.map pos) (S.pathObj (r.map pos) N)) =
      S.pathObj (w'.map pos) N)
    (n : ℕ) (x : (valueAt Y).obj N 0) :
    ((upIncl T (w.map pos) N Y ≫
      (valueAt Y).map (eqToHom e₁ ≫ S.pathMap (l.map pos) f ≫ eqToHom e₂)) n).hom
        (genWord w ((valueAt Y).obj N) n x) =
      c n • ((upIncl T (w'.map pos) N Y) n).hom (genWord w' ((valueAt Y).obj N) n x) := by
  subst hw hw'
  have p₁ : (onValues h₁ Pr₂).pathObj ((l ++ m ++ r).map pos) N =
      (onValues h₁ Pr₂).pathObj (l.map pos) ((onValues h₁ Pr₂).pathObj (m.map pos)
        ((onValues h₁ Pr₂).pathObj (r.map pos) N)) := by
    simp [pathObj_append]
  have p₂ : (onValues h₁ Pr₂).pathObj (l.map pos) ((onValues h₁ Pr₂).pathObj (m'.map pos)
      ((onValues h₁ Pr₂).pathObj (r.map pos) N)) =
        (onValues h₁ Pr₂).pathObj ((l ++ m' ++ r).map pos) N := by
    simp [pathObj_append]
  have key : ∀ u u' : SignedSequence I, u = l.map pos ++ m.map pos ++ r.map pos →
      u' = l.map pos ++ m'.map pos ++ r.map pos → ∀ e₁ e₂ p₁ p₂,
      T.inclPath u N ≫ eqToHom e₁ ≫ S.pathMap (l.map pos) f ≫ eqToHom e₂ =
        (eqToHom p₁ ≫ (onValues h₁ Pr₂).pathMap (l.map pos)
          (g ((onValues h₁ Pr₂).pathObj (r.map pos) N)) ≫ eqToHom p₂) ≫ T.inclPath u' N := by
    rintro _ _ rfl rfl e₁ e₂ p₁ p₂
    exact T.inclPath_slice _ _ _ _ N (hg _) hf e₁ e₂ p₁ p₂
  have hs := key _ _ (by simp) (by simp) e₁ e₂ p₁ p₂
  obtain ⟨E₁, E₂, hv⟩ : ∃ E₁ E₂, (valueAt Y).map (eqToHom p₁ ≫
      (onValues h₁ Pr₂).pathMap (l.map pos) (g ((onValues h₁ Pr₂).pathObj (r.map pos) N)) ≫
        eqToHom p₂) = eqToHom E₁ ≫ (lowestAction P a₁).pathMap (l.map pos)
          (g₀ ((valueAt Y).obj ((onValues h₁ Pr₂).pathObj (r.map pos) N))) ≫ eqToHom E₂ := by
    refine ⟨(congrArg (valueAt Y).obj p₁).trans ((valueAt_postPath h₁ _ _ Y).trans
      (congrArg ((lowestAction P a₁).pathObj _) (valueAt_postPath h₁ _ _ Y))),
      ((congrArg ((lowestAction P a₁).pathObj _) (valueAt_postPath h₁ _ _ Y).symm).trans
        (valueAt_postPath h₁ _ _ Y).symm).trans (congrArg (valueAt Y).obj p₂), ?_⟩
    simp only [Functor.map_comp, eqToHom_map, valueAt_postPath_map h₁, hg₀, pathMap_comp,
      pathMap_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hu : upIncl T ((l ++ m ++ r).map pos) N Y ≫
      (valueAt Y).map (eqToHom e₁ ≫ S.pathMap (l.map pos) f ≫ eqToHom e₂) =
        (eqToHom (valueAt_postPath h₁ _ N Y).symm ≫ eqToHom E₁ ≫
          (lowestAction P a₁).pathMap (l.map pos)
            (g₀ ((valueAt Y).obj ((onValues h₁ Pr₂).pathObj (r.map pos) N))) ≫ eqToHom E₂ ≫
          eqToHom (valueAt_postPath h₁ _ N Y)) ≫ upIncl T ((l ++ m' ++ r).map pos) N Y := by
    rw [upIncl, upIncl, Category.assoc, ← Functor.map_comp, hs, Functor.map_comp, hv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hu]
  have hg' : ∀ {V V' : Modules P a₁} (e : V = V'), g₀ V =
      eqToHom (congrArg ((lowestAction P a₁).pathObj (m.map pos)) e) ≫ g₀ V' ≫
        eqToHom (congrArg ((lowestAction P a₁).pathObj (m'.map pos)) e.symm) := by
    rintro V _ rfl
    simp
  have hact : ∀ u u' : List I, u = l ++ (m ++ r) → u' = l ++ (m' ++ r) → ∀ q₁ q₂,
      ActsOnGen u u' ((valueAt Y).obj N) c (eqToHom q₁ ≫ (lowestAction P a₁).pathMap (l.map pos)
        (g₀ ((lowestAction P a₁).pathObj (r.map pos) ((valueAt Y).obj N))) ≫ eqToHom q₂) := by
    rintro _ _ rfl rfl q₁ q₂
    have e : (lowestAction P a₁).pathObj ((m ++ r).map pos) ((valueAt Y).obj N) =
        (lowestAction P a₁).pathObj (m.map pos)
          ((lowestAction P a₁).pathObj (r.map pos) ((valueAt Y).obj N)) := by
      simp [pathObj_append]
    have e' : (lowestAction P a₁).pathObj (m'.map pos)
        ((lowestAction P a₁).pathObj (r.map pos) ((valueAt Y).obj N)) =
          (lowestAction P a₁).pathObj ((m' ++ r).map pos) ((valueAt Y).obj N) := by
      simp [pathObj_append]
    have h := (hc ((valueAt Y).obj N) e e').slice (by simp [hmm])
      (fun n hn => hadd n (by simpa using hn)) l
      (by simp [pathObj_append]) (by simp [pathObj_append])
    simpa only [pathMap_comp, pathMap_eqToHom, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc] using h
  rw [hg' (valueAt_postPath h₁ (r.map pos) N Y)]
  simp only [pathMap_comp, pathMap_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [← map_smul, ← hact (l ++ m ++ r) (l ++ m' ++ r) (List.append_assoc _ _ _)
    (List.append_assoc _ _ _) (by simp [pathObj_append]) (by simp [pathObj_append]) n x]
  simp only [Pi.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- A dot at a place of an upward word. -/
theorem upIncl_dot (l r : List I) (i : I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory)
    {w : List I} (hw : w = l ++ i :: r)
    (e₁ : S.pathObj (w.map pos) N =
      S.pathObj (l.map pos) ((S.G (pos i)).obj (S.pathObj (r.map pos) N)))
    (e₂ : S.pathObj (l.map pos) ((S.G (pos i)).obj (S.pathObj (r.map pos) N)) =
      S.pathObj (w.map pos) N) (n : ℕ) (x : (valueAt Y).obj N 0) :
    ((upIncl T (w.map pos) N Y ≫ (valueAt Y).map (eqToHom e₁ ≫
      S.pathMap (l.map pos) ((S.dot i).app (S.pathObj (r.map pos) N)) ≫ eqToHom e₂)) n).hom
        (genWord w ((valueAt Y).obj N) n x) =
      cyclotomicMk P n a₁ (SizeAlgebra.X P r.length) •
        ((upIncl T (w.map pos) N Y) n).hom (genWord w ((valueAt Y).obj N) n x) :=
  upIncl_slice T l r (m := [i]) (m' := [i]) N Y (g := fun W => ((onValues h₁ Pr₂).dot i).app W)
    (fun f => ((onValues h₁ Pr₂).dot i).naturality f) (g₀ := fun W => (dotNat i).app W)
    (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm) (T.inclPath_dot i _)
    (fun W _ _ n x => actsOnGen_dot i r W n x)
    (c := fun n => cyclotomicMk P n a₁ (SizeAlgebra.X P r.length)) rfl (fun n hn => by
      simp only [List.length_singleton] at hn
      rw [addStrandQuot_mk, addStrand_X (by omega)])
    (by simpa using hw) (by simpa using hw) e₁ e₂ n x

/-- A crossing at a place of an upward word. -/
theorem upIncl_cross (l r : List I) (i j : I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory)
    {w w' : List I}
    (hw : w = l ++ i :: j :: r) (hw' : w' = l ++ j :: i :: r)
    (e₁ : S.pathObj (w.map pos) N = S.pathObj (l.map pos)
      ((S.G (pos i)).obj ((S.G (pos j)).obj (S.pathObj (r.map pos) N))))
    (e₂ : S.pathObj (l.map pos) ((S.G (pos j)).obj ((S.G (pos i)).obj (S.pathObj (r.map pos) N))) =
      S.pathObj (w'.map pos) N) (n : ℕ) (x : (valueAt Y).obj N 0) :
    ((upIncl T (w.map pos) N Y ≫ (valueAt Y).map (eqToHom e₁ ≫
      S.pathMap (l.map pos) (S.crossApp i j (S.pathObj (r.map pos) N)) ≫ eqToHom e₂)) n).hom
        (genWord w ((valueAt Y).obj N) n x) =
      ((crossSign i j : k) • cyclotomicMk P n a₁ (SizeAlgebra.T P r.length)) •
        ((upIncl T (w'.map pos) N Y) n).hom (genWord w' ((valueAt Y).obj N) n x) :=
  upIncl_slice T l r (m := [i, j]) (m' := [j, i]) N Y
    (g := fun W => (onValues h₁ Pr₂).crossApp i j W)
    (fun f => (onValues h₁ Pr₂).crossApp_naturality i j f) (g₀ := fun W => crossHom i j W)
    (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm) (T.inclPath_cross i j _)
    (fun W _ _ n x => actsOnGen_cross i j r W n x)
    (c := fun n => (crossSign i j : k) • cyclotomicMk P n a₁ (SizeAlgebra.T P r.length)) rfl
    (fun n hn => by
      simp only [List.length_cons, List.length_nil] at hn
      rw [map_smul, addStrandQuot_mk, addStrand_T (by omega)])
    (by simpa using hw) (by simpa using hw') e₁ e₂ n x

lemma downObj_append : ∀ (l r : List I) (V : Modules P a₂),
    downObj (l ++ r) V = downObj r (downObj l V)
  | [], _, _ => rfl
  | i :: l, r, V => downObj_append l r ((restrict i).obj V)

lemma downMap_comp : ∀ (q : List I) {U V W : Modules P a₂} (f : U ⟶ V) (g : V ⟶ W),
    downMap q (f ≫ g) = downMap q f ≫ downMap q g
  | [], _, _, _, _, _ => rfl
  | i :: q, _, _, _, f, g => by
    rw [downMap, Functor.map_comp]
    exact downMap_comp q _ _

lemma downMap_smul : ∀ (q : List I) {U V : Modules P a₂} (c : k) (f : U ⟶ V),
    downMap q (c • f) = c • downMap q f
  | [], _, _, _, _ => rfl
  | i :: q, _, _, c, f => by
    rw [downMap, Functor.map_smul]
    exact downMap_smul q c _

lemma readDown_smul : ∀ (q : List I) (V : Modules P a₂) (n : ℕ) (c : k) (y : downObj q V 0),
    readDown q V n (algebraMap k (CyclotomicAlgebra P 0 a₂) c • y) =
      algebraMap k (CyclotomicAlgebra P n a₂) c • readDown q V n y
  | [], _, 0, _, _ => rfl
  | [], _, _ + 1, _, _ => (smul_zero _).symm
  | _ :: _, _, 0, _, _ => (smul_zero _).symm
  | i :: q, V, n + 1, c, y => by
    refine (congrArg (readStep i V n) (readDown_smul q ((restrict i).obj V) n c y)).trans ?_
    rw [readStep_smul, AlgHom.commutes]
    rfl

lemma downMap_eqToHom : ∀ (q : List I) {U V : Modules P a₂} (e : U = V),
    downMap q (eqToHom e) = eqToHom (congrArg (downObj q) e)
  | [], _, _, _ => rfl
  | i :: q, _, _, e => by
    rw [downMap, eqToHom_map]
    exact downMap_eqToHom q _

/-- A family after restrictions is that family at the restricted module. -/
lemma downSlice_eq {r r' : List I} (g : ∀ V : Modules P a₂, downObj r V ⟶ downObj r' V) :
    ∀ (l : List I) (V : Modules P a₂), downSlice g l V =
      eqToHom (downObj_append l r V) ≫ g (downObj l V) ≫ eqToHom (downObj_append l r' V).symm
  | [], _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | i :: l, V => downSlice_eq g l ((restrict i).obj V)

/-- A map at a place of a downward word acts on the block as it does there. -/
lemma downIncl_slice (l r : List I) {m m' : List I} (N : Presheaves Pr₁ Pr₂)
    (Y : Pr₂.FullSubcategory)
    {g : ∀ W : Presheaves Pr₁ Pr₂, (onArguments Pr₁ h₂).pathObj (m.map neg) W ⟶
      (onArguments Pr₁ h₂).pathObj (m'.map neg) W}
    (hg : ∀ {W W' : Presheaves Pr₁ Pr₂} (f : W ⟶ W'), (onArguments Pr₁ h₂).pathMap (m.map neg) f
        ≫ g W' =
      g W ≫ (onArguments Pr₁ h₂).pathMap (m'.map neg) f)
    {γ : ∀ Z : Pr₂.FullSubcategory, (subAction h₂).backObj (m'.map neg) Z ⟶ (subAction h₂).backObj
        (m.map neg) Z}
    (hγ : ∀ (W : Presheaves Pr₁ Pr₂) (Z : Pr₂.FullSubcategory), (valueAt Z).map (g W) = eqToHom
        (valueAt_prePath _ W Z) ≫
      valueMap W (γ Z) ≫ eqToHom (valueAt_prePath _ W Z).symm)
    {γ₀ : ∀ V : Modules P a₂, downObj m' V ⟶ downObj m V}
    (hγ₀ : ∀ Z : Pr₂.FullSubcategory, (γ Z).hom = eqToHom (backObj_obj m' Z) ≫ γ₀ Z.obj ≫
      eqToHom (backObj_obj m Z).symm)
    {f : S.pathObj (m.map neg) (S.pathObj (r.map neg) N) ⟶
      S.pathObj (m'.map neg) (S.pathObj (r.map neg) N)}
    (hf : T.symm.inclPath (m.map neg) (S.pathObj (r.map neg) N) ≫ f =
      g (S.pathObj (r.map neg) N) ≫ T.symm.inclPath (m'.map neg) (S.pathObj (r.map neg) N))
    {c : ∀ n, CyclotomicAlgebra P n a₂}
    (hc : ActsOnRead (m' ++ r) (m ++ r) c fun V => eqToHom (downObj_append m' r V) ≫
      downMap r (γ₀ V) ≫ eqToHom (downObj_append m r V).symm)
    (hmm : m'.length = m.length)
    (hadd : ∀ n, m.length + r.length ≤ n → addStrandQuot P n a₂ (c n) = c (n + 1))
    {w w' : List I} (hw : w = l ++ m ++ r) (hw' : w' = l ++ m' ++ r)
    (e₁ : S.pathObj (w.map neg) N =
      S.pathObj (l.map neg) (S.pathObj (m.map neg) (S.pathObj (r.map neg) N)))
    (e₂ : S.pathObj (l.map neg) (S.pathObj (m'.map neg) (S.pathObj (r.map neg) N)) =
      S.pathObj (w'.map neg) N) :
    ∃ G : (subAction h₂).backObj (w'.map neg) Y ⟶ (subAction h₂).backObj (w.map neg) Y,
      downIncl T (w.map neg) N Y ≫
          (valueAt Y).map (eqToHom e₁ ≫ S.pathMap (l.map neg) f ≫ eqToHom e₂) =
        valueMap N G ≫ downIncl T (w'.map neg) N Y ∧
      ∀ n y, readBack w Y n ((G.hom 0).hom y) = c n • readBack w' Y n y := by
  subst hw hw'
  have p₁ : (onArguments Pr₁ h₂).pathObj ((l ++ m ++ r).map neg) N =
      (onArguments Pr₁ h₂).pathObj (l.map neg) ((onArguments Pr₁ h₂).pathObj (m.map neg)
        ((onArguments Pr₁ h₂).pathObj (r.map neg) N)) := by
    simp [pathObj_append]
  have p₂ : (onArguments Pr₁ h₂).pathObj (l.map neg) ((onArguments Pr₁ h₂).pathObj (m'.map neg)
      ((onArguments Pr₁ h₂).pathObj (r.map neg) N)) =
        (onArguments Pr₁ h₂).pathObj ((l ++ m' ++ r).map neg) N := by
    simp [pathObj_append]
  have key : ∀ u u' : SignedSequence I, u = l.map neg ++ m.map neg ++ r.map neg →
      u' = l.map neg ++ m'.map neg ++ r.map neg → ∀ e₁ e₂ p₁ p₂,
      T.symm.inclPath u N ≫ eqToHom e₁ ≫ S.pathMap (l.map neg) f ≫ eqToHom e₂ =
        (eqToHom p₁ ≫ (onArguments Pr₁ h₂).pathMap (l.map neg)
          (g ((onArguments Pr₁ h₂).pathObj (r.map neg) N)) ≫ eqToHom p₂) ≫
            T.symm.inclPath u' N := by
    rintro _ _ rfl rfl e₁ e₂ p₁ p₂
    exact T.symm.inclPath_slice _ _ _ _ N (hg _) hf e₁ e₂ p₁ p₂
  have hs := key _ _ (by simp) (by simp) e₁ e₂ p₁ p₂
  have b : ∀ m : List I, (subAction h₂).backObj ((l ++ m ++ r).map neg) Y =
      (subAction h₂).backObj (r.map neg) ((subAction h₂).backObj (m.map neg)
          ((subAction h₂).backObj (l.map neg) Y)) := by
    simp [backObj_append]
  refine ⟨eqToHom (b m') ≫ (subAction h₂).backMap (r.map neg) (γ ((subAction h₂).backObj
      (l.map neg) Y)) ≫
    eqToHom (b m).symm, ?_, fun n y => ?_⟩
  · obtain ⟨E₁, E₂, hv⟩ : ∃ E₁ E₂, (valueAt Y).map (eqToHom p₁ ≫
        (onArguments Pr₁ h₂).pathMap (l.map neg) (g ((onArguments Pr₁ h₂).pathObj (r.map neg) N)) ≫
          eqToHom p₂) = eqToHom E₁ ≫
            valueMap N ((subAction h₂).backMap (r.map neg) (γ ((subAction h₂).backObj
                (l.map neg) Y))) ≫
              eqToHom E₂ := by
      refine ⟨(congrArg (valueAt Y).obj p₁).trans ((valueAt_prePath _ _ Y).trans
        ((valueAt_prePath _ _ _).trans (valueAt_prePath _ _ _))),
        ((valueAt_prePath _ _ _).symm.trans ((valueAt_prePath _ _ _).symm.trans
          (valueAt_prePath _ _ Y).symm)).trans (congrArg (valueAt Y).obj p₂), ?_⟩
      simp only [Functor.map_comp, eqToHom_map, valueAt_prePath_map, hγ, valueMap_prePath,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rw [downIncl, downIncl, Category.assoc, ← Functor.map_comp, hs, Functor.map_comp, hv,
      ← valueMap_comp, ← valueMap_comp, valueMap_eqToHom, valueMap_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc]
  · let F : ∀ V : Modules P a₂, downObj (m' ++ r) V ⟶ downObj (m ++ r) V := fun V =>
      eqToHom (downObj_append m' r V) ≫ downMap r (γ₀ V) ≫ eqToHom (downObj_append m r V).symm
    have h := ActsOnRead.slice (g := F) hc (by simp [hmm])
      (fun n hn => hadd n (by simpa [hmm] using hn)) l
    have hread : ∀ u u' : List I, u = l ++ (m' ++ r) → u' = l ++ (m ++ r) → ∀ q₁ q₂ z,
        readDown u' Y.obj n (((eqToHom q₁ ≫ downSlice F l Y.obj ≫ eqToHom q₂) 0).hom z) =
          c n • readDown u Y.obj n z := by
      rintro _ _ rfl rfl q₁ q₂ z
      simpa using h Y.obj n z
    have hγ₀' : ∀ {V V' : Modules P a₂} (e : V = V'), γ₀ V =
        eqToHom (congrArg (downObj m') e) ≫ γ₀ V' ≫
          eqToHom (congrArg (downObj m) e.symm) := by
      rintro V _ rfl
      simp
    have he : ∀ {U U' : Pr₂.FullSubcategory} (e : U = U'),
        (eqToHom e).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj e) := by
      rintro U _ rfl
      rfl
    obtain ⟨q₁, q₂, hG⟩ : ∃ q₁ q₂, (eqToHom (b m') ≫ (subAction h₂).backMap (r.map neg)
        (γ ((subAction h₂).backObj (l.map neg) Y)) ≫ eqToHom (b m).symm).hom ≫
          eqToHom (backObj_obj (l ++ m ++ r) Y) = eqToHom (backObj_obj (l ++ m' ++ r) Y) ≫
            eqToHom q₁ ≫ downSlice F l Y.obj ≫ eqToHom q₂ := by
      refine ⟨congrArg (downObj · Y.obj) (List.append_assoc _ _ _),
        congrArg (downObj · Y.obj) (List.append_assoc _ _ _).symm, ?_⟩
      simp only [ObjectProperty.FullSubcategory.comp_hom, he, backMap_hom, hγ₀, downSlice_eq, F,
        hγ₀' (backObj_obj l Y), downMap_comp, downMap_eqToHom, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc]
    have hy := congrArg (fun φ => (φ 0).hom y) hG
    simp only [Pi.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hy
    show readDown _ Y.obj n _ = c n • readDown _ Y.obj n _
    refine (congrArg (readDown (l ++ m ++ r) Y.obj n) hy).trans ?_
    exact hread _ _ (List.append_assoc _ _ _) (List.append_assoc _ _ _) q₁ q₂ _

/-- A mate of a dot at a place of a downward word. -/
theorem downIncl_mateDot (l r : List I) (i : I) (N : Presheaves Pr₁ Pr₂) (Y : Pr₂.FullSubcategory)
    {w : List I}
    (hw : w = l ++ i :: r)
    (e₁ : S.pathObj (w.map neg) N =
      S.pathObj (l.map neg) ((S.G (neg i)).obj (S.pathObj (r.map neg) N)))
    (e₂ : S.pathObj (l.map neg) ((S.G (neg i)).obj (S.pathObj (r.map neg) N)) =
      S.pathObj (w.map neg) N) :
    ∃ G : (subAction h₂).backObj (w.map neg) Y ⟶ (subAction h₂).backObj (w.map neg) Y,
      downIncl T (w.map neg) N Y ≫ (valueAt Y).map (eqToHom e₁ ≫
          S.pathMap (l.map neg) (S.mateDot i (S.pathObj (r.map neg) N)) ≫ eqToHom e₂) =
        valueMap N G ≫ downIncl T (w.map neg) N Y ∧
      ∀ n y, readBack w Y n ((G.hom 0).hom y) =
        cyclotomicMk P n a₂ (SizeAlgebra.X P r.length) • readBack w Y n y :=
  downIncl_slice T l r (m := [i]) (m' := [i]) N Y (g := fun W => (onArguments Pr₁ h₂).mateDot i W)
    (fun f => (onArguments Pr₁ h₂).mateDot_naturality i f) (γ := fun Z =>
        (subAction h₂).mateDot i Z)
    (fun W Z => (congrArg InducedCategory.Hom.hom (preAction_mateDot_app Pr₁.FullSubcategory
        (subAction h₂) i W Z)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (γ₀ := fun V => (lowestAction P a₂).mateDot i V)
    (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (T.symm.inclPath_mateDot i _)
    (c := fun n => cyclotomicMk P n a₂ (SizeAlgebra.X P r.length))
    (fun V n y => by
      show readDown (i :: r) V n
        (((𝟙 _ ≫ downMap r ((lowestAction P a₂).mateDot i V) ≫ 𝟙 _) 0).hom y) = _
      rw [Category.id_comp, Category.comp_id]
      exact actsOnRead_mateDot i r V n y)
    rfl (fun n hn => by
      simp only [List.length_singleton] at hn
      rw [addStrandQuot_mk, addStrand_X (by omega)])
    (by simpa using hw) (by simpa using hw) e₁ e₂

lemma valueAt_mateCross (i j : I) (W : Presheaves Pr₁ Pr₂) (Z : Pr₂.FullSubcategory) :
    (valueAt Z).map ((onArguments Pr₁ h₂).mateCross i j W) =
      valueMap W ((crossSign i j : k) • (subAction h₂).mateCross i j Z) := by
  simp only [valueAt, Functor.comp_map, LinearPresheaf.eval, evaluation_obj_map,
    ObjectProperty.ι_map]
  rw [preAction_mateCross_app]
  exact congrArg InducedCategory.Hom.hom (W.map_op_smul _ _).symm

/-- A mate of a crossing at a place of a downward word: the two signs cancel. -/
theorem downIncl_mateCross (l r : List I) (i j : I) (N : Presheaves Pr₁ Pr₂)
    (Y : Pr₂.FullSubcategory) {w w' : List I}
    (hw : w = l ++ i :: j :: r) (hw' : w' = l ++ j :: i :: r)
    (e₁ : S.pathObj (w.map neg) N = S.pathObj (l.map neg)
      ((S.G (neg i)).obj ((S.G (neg j)).obj (S.pathObj (r.map neg) N))))
    (e₂ : S.pathObj (l.map neg) ((S.G (neg j)).obj ((S.G (neg i)).obj (S.pathObj (r.map neg) N))) =
      S.pathObj (w'.map neg) N) :
    ∃ G : (subAction h₂).backObj (w'.map neg) Y ⟶ (subAction h₂).backObj (w.map neg) Y,
      downIncl T (w.map neg) N Y ≫ (valueAt Y).map (eqToHom e₁ ≫
          S.pathMap (l.map neg) (S.mateCross i j (S.pathObj (r.map neg) N)) ≫ eqToHom e₂) =
        valueMap N G ≫ downIncl T (w'.map neg) N Y ∧
      ∀ n y, readBack w Y n ((G.hom 0).hom y) =
        cyclotomicMk P n a₂ (SizeAlgebra.T P r.length) • readBack w' Y n y :=
  downIncl_slice T l r (m := [i, j]) (m' := [j, i]) N Y
    (g := fun W => (onArguments Pr₁ h₂).mateCross i j W)
    (fun f => (onArguments Pr₁ h₂).mateCross_naturality i j f)
    (γ := fun Z => (crossSign i j : k) • (subAction h₂).mateCross i j Z)
    (fun W Z => (valueAt_mateCross i j W Z).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (γ₀ := fun V => (crossSign i j : k) • (lowestAction P a₂).mateCross i j V)
    (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (T.symm.inclPath_mateCross i j _)
    (c := fun n => cyclotomicMk P n a₂ (SizeAlgebra.T P r.length))
    (fun V n y => by
      show readDown (i :: j :: r) V n (((𝟙 _ ≫ downMap r ((crossSign i j : k) •
        (lowestAction P a₂).mateCross i j V) ≫ 𝟙 _) 0).hom y) = _
      rw [Category.id_comp, Category.comp_id, downMap_smul]
      refine ((readDown_smul _ _ _ _ _).trans
        (congrArg (_ • ·) (actsOnRead_mateCross i j r V n y))).trans ?_
      have hs : (crossSign i j : k) * crossSign i j = 1 := crossSign_mul_self i j
      show _ • _ • readDown (j :: i :: r) V n y = _ • readDown (j :: i :: r) V n y
      rw [smul_smul, ← Algebra.smul_def, smul_smul, hs, one_smul])
    rfl (fun n hn => by
      simp only [List.length_cons, List.length_nil] at hn
      rw [addStrandQuot_mk, addStrand_T (by omega)])
    (by simpa using hw) (by simpa using hw') e₁ e₂

end Cyclotomic

end Canon.KLR

end
