import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Exchange

/-!
# Families of exchanges along tensoring

Tensoring with an object, read between named objects, and the exchanges that the interchange of a
linear Gray category gives along it.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k]

/-- The identification of the 1-morphisms between equal objects. -/
def castHom {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a') (hb : b = b') :
    (a ⟶ b) ⥤ (a' ⟶ b') := by
  subst ha; subst hb; exact 𝟭 _

theorem castHom_obj_heq {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) : HEq ((castHom ha hb).obj f) f := by
  subst ha; subst hb; rfl

theorem castHom_map_heq {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} (η : f ⟶ g) : HEq ((castHom ha hb).map η) η := by
  subst ha; subst hb; rfl

theorem castHom_self {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) :
    castHom h h = castEnd h := by
  subst h; rfl

/-- Functors on the 1-morphisms between indexed objects that preserve composition and both
whiskerings. -/
structure Along {κ : Type*} (A B : LinearTwoCat.{w, u} k) (o : κ → A) (o' : κ → B) where
  /-- The functors. -/
  map (s t : κ) : (o s ⟶ o t) ⥤ (o' s ⟶ o' t)
  map_id (s : κ) : (map s s).obj (𝟙 (o s)) = 𝟙 (o' s)
  map_comp {s t r : κ} (p : o s ⟶ o t) (q : o t ⟶ o r) :
    (map s r).obj (p ≫ q) = (map s t).obj p ≫ (map t r).obj q
  map_whiskerLeft {s t r : κ} (p : o s ⟶ o t) {q q' : o t ⟶ o r} (θ : q ⟶ q') :
    (map s r).map (p ◁ θ) = eqToHom (map_comp p q) ≫
      ((map s t).obj p ◁ (map t r).map θ) ≫ eqToHom (map_comp p q').symm
  map_whiskerRight {s t r : κ} {p p' : o s ⟶ o t} (η : p ⟶ p') (q : o t ⟶ o r) :
    (map s r).map (η ▷ q) = eqToHom (map_comp p q) ≫
      ((map s t).map η ▷ (map t r).obj q) ≫ eqToHom (map_comp p' q).symm

/-- A strict 2-functor between named objects. -/
def Along.ofFun {κ : Type*} {A B : LinearTwoCat.{w, u} k} {f : A → B} (F : LinearTwoFun A B f)
    (o : κ → A) (o' : κ → B) (h : ∀ s, f (o s) = o' s) : Along A B o o' where
  map s t := F.map (o s) (o t) ⋙ castHom (h s) (h t)
  map_id s := by
    obtain rfl : (fun s => f (o s)) = o' := funext h
    exact F.map_id _
  map_comp p q := by
    obtain rfl : (fun s => f (o s)) = o' := funext h
    exact F.map_comp p q
  map_whiskerLeft p q q' θ := by
    obtain rfl : (fun s => f (o s)) = o' := funext h
    exact F.map_whiskerLeft p θ
  map_whiskerRight η q := by
    obtain rfl : (fun s => f (o s)) = o' := funext h
    exact F.map_whiskerRight η q

variable {κ : Type*} {A B : LinearTwoCat.{w, u} k} {o : κ → A} {o' : κ → B}

/-- Squares that differ by transports commute with the transports. -/
theorem squareComm_eqToHom {a b : B} {Za : a ⟶ a} {Zb : b ⟶ b} {x y : a ⟶ b} (e : x = y)
    (n : Za ≫ x ≅ x ≫ Zb) (m : Za ≫ y ≅ y ≫ Zb)
    (h : n.hom = eqToHom (congrArg (Za ≫ ·) e) ≫ m.hom ≫ eqToHom (congrArg (· ≫ Zb) e.symm)) :
    SquareComm n m (eqToHom e) (eqToHom e) := by
  subst e
  simp [SquareComm, h]

/-- 2-morphisms commuting between the ends of squares commute between the legs of the inverse
squares. -/
theorem legsComm_symm {a b a' b' : B} {x x' : a ⟶ b} {y y' : a' ⟶ b'} {u : a ⟶ a'} {v : b ⟶ b'}
    {n : u ≫ y ≅ x ≫ v} {m : u ≫ y' ≅ x' ≫ v} {s : x ⟶ x'} {t : y ⟶ y'}
    (h : SquareComm n m s t) : LegsComm n.symm m.symm s t := by
  unfold LegsComm SquareComm at *
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Endomorphisms of the named objects with exchanges past the values of the functors. -/
structure Family (P : Along A B o o') where
  /-- The endomorphisms. -/
  endo (s : κ) : o' s ⟶ o' s
  /-- The exchanges. -/
  iso {s t : κ} (p : o s ⟶ o t) : endo s ≫ (P.map s t).obj p ≅ (P.map s t).obj p ≫ endo t
  natural {s t : κ} {p p' : o s ⟶ o t} (η : p ⟶ p') :
    SquareComm (iso p) (iso p') ((P.map s t).map η) ((P.map s t).map η)
  comp {s t r : κ} (p : o s ⟶ o t) (q : o t ⟶ o r) :
    SquareComm (iso (p ≫ q)) (pasteNat (iso p) (iso q)) (eqToHom (P.map_comp p q))
      (eqToHom (P.map_comp p q))

/-- Interchange on the left of named objects with an endomorphism of the right factor. -/
def interchangeRight {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι} {e : D.hom j l}
    (v : e ⟶ e) (o : κ → D.hom i j) (o' : κ → D.hom i l) (h : ∀ s, D.tensor (o s) e = o' s) :
    Family (Along.ofFun (D.right e) o o' h) where
  endo s := (castEnd (h s)).obj (((D.left (o s)).map e e).obj v)
  iso {s t} p := castSquare (h s) (h t) (D.interchange p v).symm
    (castHom_obj_heq (h s) (h t) _).symm
  natural {s t p p'} η := by
    obtain rfl : (fun s => D.tensor (o s) e) = o' := funext h
    have hn := D.interchange_natural_left η v
    exact SquareComm.of_legsComm (n := D.interchange p v) (m := D.interchange p' v) hn
  comp {s t r} p q := by
    obtain rfl : (fun s => D.tensor (o s) e) = o' := funext h
    have hn := D.interchange_comp_left p q v
    change SquareComm (D.interchange (p ≫ q) v).symm
      (pasteNat (D.interchange p v).symm (D.interchange q v).symm) (eqToHom _) (eqToHom _)
    refine SquareComm.of_inv_eq (eqToIso ((D.right e).map_comp p q))
      (eqToIso ((D.right e).map_comp p q)) ?_
    simp [pasteNat, hn, Bicategory.Strict.associator_eqToIso]

/-- Interchange on the right of named objects with an endomorphism of the left factor. -/
def interchangeLeft {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι} {a : D.hom i j}
    (c : a ⟶ a) (o : κ → D.hom j l) (o' : κ → D.hom i l) (h : ∀ s, D.tensor a (o s) = o' s) :
    Family (Along.ofFun (D.left a) o o' h) where
  endo s := (castEnd (h s)).obj (((D.right (o s)).map a a).obj c)
  iso {s t} p := castSquare (h s) (h t) (D.interchange c p)
    (castHom_obj_heq (h s) (h t) _).symm
  natural {s t p p'} η := by
    obtain rfl : (fun s => D.tensor a (o s)) = o' := funext h
    exact D.interchange_natural_right c η
  comp {s t r} p q := by
    obtain rfl : (fun s => D.tensor a (o s)) = o' := funext h
    have hn := D.interchange_comp_right c p q
    change SquareComm (D.interchange c (p ≫ q))
      (pasteNat (D.interchange c p) (D.interchange c q)) (eqToHom _) (eqToHom _)
    refine squareComm_eqToHom ((D.left a).map_comp p q) _ _ ?_
    simp [pasteNat, hn]

/-- A 2-morphism of the right factor commutes with interchange. -/
theorem legsComm_interchangeRight {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι}
    {e : D.hom j l} {v v' : e ⟶ e} (θ : v ⟶ v') (o : κ → D.hom i j) (o' : κ → D.hom i l)
    (h : ∀ s, D.tensor (o s) e = o' s) {s t : κ} (p : o s ⟶ o t) :
    LegsComm ((interchangeRight D v o o' h).iso p) ((interchangeRight D v' o o' h).iso p)
      ((castEnd (h s)).map (((D.left (o s)).map e e).map θ))
      ((castEnd (h t)).map (((D.left (o t)).map e e).map θ)) := by
  obtain rfl : (fun s => D.tensor (o s) e) = o' := funext h
  exact legsComm_symm (n := D.interchange p v) (m := D.interchange p v')
    (D.interchange_natural_right p θ)

namespace Family

variable {P : Along A B o o'} (Φ : Family P)

/-- The exchange past an identity is the identity square. -/
theorem iso_id (s : κ) : SquareComm (Φ.iso (𝟙 (o s))) (idNat (Φ.endo s))
    (eqToHom (P.map_id s)) (eqToHom (P.map_id s)) := by
  let e := eqToIso (P.map_id s)
  let n := conjSquare (Φ.iso (𝟙 (o s))) e e
  have hn : SquareComm (Φ.iso (𝟙 (o s))) n e.hom e.hom := conjSquare_squareComm _ _ _
  suffices n = idNat (Φ.endo s) by rw [← this]; exact hn
  refine eq_idNat_of_idempotent ?_
  have h2 := ((SquareComm.inv e e hn).whiskerLeft n).comp
    ((SquareComm.inv e e hn).whiskerRight (Φ.iso (𝟙 (o s))))
  have h3 := h2.comp ((SquareComm.inv (eqToIso (P.map_comp _ _)) (eqToIso (P.map_comp _ _))
    (Φ.comp (𝟙 (o s)) (𝟙 (o s)))).comp ((Φ.natural (λ_ (𝟙 (o s))).hom).comp hn))
  convert h3 using 1 <;>
    simp [e, Bicategory.Strict.leftUnitor_eqToIso, eqToHom_map,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]

end Family

namespace Family

/-- A family along identity functors is natural and monoidal on the category itself. -/
theorem of_map_eq_id {A : LinearTwoCat.{w, u} k} {P : Along A A (id : A → A) id} (Φ : Family P)
    (hP : ∀ s t, HEq (P.map s t) (𝟭 (s ⟶ t)))
    (σ : ∀ {s t : A} (p : s ⟶ t), Φ.endo s ≫ p ≅ p ≫ Φ.endo t)
    (hσ : ∀ {s t : A} (p : s ⟶ t), HEq (Φ.iso p).hom (σ p).hom) :
    (∀ {s t : A} {p p' : s ⟶ t} (η : p ⟶ p'), SquareComm (σ p) (σ p') η η) ∧
    (∀ {s t r : A} (p : s ⟶ t) (q : t ⟶ r), pasteNat (σ p) (σ q) = σ (p ≫ q)) := by
  obtain ⟨map, map_id, map_comp, wl, wr⟩ := P
  obtain rfl : map = fun s t => 𝟭 (s ⟶ t) := funext fun s => funext fun t => eq_of_heq (hP s t)
  have he : ∀ {s t : A} (p : s ⟶ t), Φ.iso p = σ p := fun p => Iso.ext (eq_of_heq (hσ p))
  refine ⟨fun {s t p p'} η => ?_, fun {s t r} p q => ?_⟩
  · rw [← he, ← he]; exact Φ.natural (s := _) (t := _) η
  · rw [← he, ← he, ← he]
    have h := Φ.comp p q
    refine Iso.ext ?_
    simpa [SquareComm] using h

end Family

/-- Equal functors stay equal, up to transport, after identifying objects. -/
theorem comp_castHom_heq {A : Type*} [Category A] {B : LinearTwoCat.{w, u} k} {a b a' b' : B}
    (ha : a = a') (hb : b = b') (P : A ⥤ (a ⟶ b)) : HEq (P ⋙ castHom ha hb) P := by
  subst ha; subst hb; rfl

/-- The exchange of the left action is natural and monoidal. -/
theorem swapLeft_laws {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι} (b : D.EndUnit j) :
    (∀ {s t : D.hom i j} {p p' : s ⟶ t} (η : p ⟶ p'),
      SquareComm (D.swapLeft b p) (D.swapLeft b p') η η) ∧
    (∀ {s t r : D.hom i j} (p : s ⟶ t) (q : t ⟶ r),
      pasteNat (D.swapLeft b p) (D.swapLeft b q) = D.swapLeft b (p ≫ q)) :=
  Family.of_map_eq_id
    (interchangeRight D b (id : D.hom i j → D.hom i j) id fun s => D.tensor_unit s)
    (fun s t => (comp_castHom_heq _ _ _).trans (D.right_unit s t))
    (fun p => D.swapLeft b p)
    (fun _ => (castSquare_hom_heq _ _ _ _).trans (castSquare_hom_heq _ _ _ _).symm)

end ShortProofs.HigherFusion.WittBimodule
