import Canon.Lemmas.Supplements.IdentificationSpace.LiftFunctor

/-!
# Squares of equivalences over given ones

Let `F : B ⟶ B'` be a strict 2-functor that is an equivalence on the categories of 1-morphisms.  A
square of equivalences in `B'` has a unique preimage in `B` with given preimages of its sides.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace Supplements.IdentificationSpace

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {B B' : LinearTwoCat.{w, u} k} {f : B → B'}
  {F : LinearTwoFun B B' f}

/-- 1-morphisms with an equivalence as image are equivalences. -/
theorem isEquivalence_of_map (hF : ∀ x y, (F.map x y).IsEquivalence) {a b : B} {p : a ⟶ b}
    (h : IsEquivalence ((F.map a b).obj p)) : IsEquivalence p := by
  obtain ⟨q, ⟨η⟩, ⟨ε⟩⟩ := h
  have := hF b a
  have := hF a a
  have := hF b b
  let i := (F.map b a).objObjPreimageIso q
  exact ⟨(F.map b a).objPreimage q, ⟨(F.map a a).preimageIso (eqToIso (F.map_id a) ≪≫ η ≪≫
    whiskerLeftIso _ i.symm ≪≫ eqToIso (F.map_comp p _).symm)⟩, ⟨(F.map b b).preimageIso
      (eqToIso (F.map_comp _ p) ≪≫ whiskerRightIso i _ ≪≫ ε ≪≫ eqToIso (F.map_id b).symm)⟩⟩

/-- A square of equivalences over a given one, with given sides. -/
theorem exists_square (hF : ∀ x y, (F.map x y).IsEquivalence) {α β γ δ : Path B}
    {ξ : Path (pathTwoCat B')} (h₁ : α.src = γ.src) (h₂ : α.tgt = δ.src) (h₃ : β.src = γ.tgt)
    (h₄ : β.tgt = δ.tgt) (hα : mapPath F α = ξ.src) (hβ : mapPath F β = ξ.tgt)
    (hγ : mapPath F γ = mapPath (source B') ξ) (hδ : mapPath F δ = mapPath (target B') ξ) :
    ∃ t : Path (pathTwoCat B), t.src = α ∧ t.tgt = β ∧ mapPath (source B) t = γ ∧
      mapPath (target B) t = δ ∧ mapPath (pathFun F) t = ξ := by
  obtain ⟨α₀, α₁, α, hα'⟩ := α
  obtain ⟨β₀, β₁, β, hβ'⟩ := β
  obtain ⟨γ₀, γ₁, γ, hγ'⟩ := γ
  obtain ⟨δ₀, δ₁, δ, hδ'⟩ := δ
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃ h₄
  obtain ⟨ξ₀, ξ₁, ⟨s, t, i⟩, hξ⟩ := ξ
  dsimp only at hα hβ
  subst hα hβ
  obtain rfl : (F.map _ _).obj γ = s := eq_of_arr (congrArg (fun x => arr (Path.mor x)) hγ)
  obtain rfl : (F.map _ _).obj δ = t := eq_of_arr (congrArg (fun x => arr (Path.mor x)) hδ)
  have := hF α₀ β₁
  change (F.map _ _).obj γ ≫ (F.map _ _).obj β ≅ (F.map _ _).obj α ≫ (F.map _ _).obj δ at i
  let e : γ ≫ β ≅ α ≫ δ := (F.map _ _).preimageIso
    (eqToIso (F.map_comp γ β) ≪≫ i ≪≫ eqToIso (F.map_comp α δ).symm)
  have he : mapSquare F e = i := Iso.ext (by simp [mapSquare, e])
  exact ⟨⟨⟨_, _, α, hα'⟩, ⟨_, _, β, hβ'⟩, ⟨γ, δ, e⟩, isEquivalence_of_map
    (F := source B) (isEquivalence_source B).1 hγ'⟩, rfl, rfl, rfl, rfl, Path.ext_arr
      (congrArg (fun j => arr (B := Path B') ⟨_, _, j⟩) he)⟩

/-- Strict 2-functors on equivalences are full and faithful on 2-morphisms when the given ones
are. -/
theorem isEquivalence_pathFun (hF : ∀ x y, (F.map x y).IsEquivalence) (x y : Path B) :
    ((pathFun F).map x y).IsEquivalence := by
  have := hF x.src y.src
  have := (isEquivalence_source B).1 x y
  have := (isEquivalence_source B').1 (mapPath F x) (mapPath F y)
  have : ((pathFun F).map x y ⋙ (source B').map _ _).IsEquivalence :=
    inferInstanceAs ((source B).map x y ⋙ F.map _ _).IsEquivalence
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ ((source B').map _ _)

/-- A square between squares of equivalences over a given one, with given sides. -/
theorem exists_square_hom (hF : ∀ x y, (F.map x y).IsEquivalence) {t t' : Path (pathTwoCat B)}
    {a : t.src ⟶ t'.src} {b : t.tgt ⟶ t'.tgt} {c : mapPath (source B) t ⟶ mapPath (source B) t'}
    {d : mapPath (target B) t ⟶ mapPath (target B) t'}
    {x : mapPath (pathFun F) t ⟶ mapPath (pathFun F) t'}
    (h₁ : Path.Hom.src a = Path.Hom.src c) (h₂ : Path.Hom.tgt a = Path.Hom.src d)
    (h₃ : Path.Hom.src b = Path.Hom.tgt c) (h₄ : Path.Hom.tgt b = Path.Hom.tgt d)
    (ha : mapPathHom F a = Path.Hom.src x) (hb : mapPathHom F b = Path.Hom.tgt x)
    (hc : mapPathHom F c = mapPathHom (source B') x)
    (hd : mapPathHom F d = mapPathHom (target B') x) :
    ∃ q : t ⟶ t', Path.Hom.src q = a ∧ Path.Hom.tgt q = b ∧ mapPathHom (source B) q = c ∧
      mapPathHom (target B) q = d ∧ mapPathHom (pathFun F) q = x := by
  obtain ⟨c₀, c₁, c⟩ := c
  obtain ⟨d₀, d₁, d⟩ := d
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃ h₄
  obtain ⟨x₀, x₁, x⟩ := x
  dsimp only at ha hb
  subst ha hb
  have := isEquivalence_pathFun hF t.src t'.tgt
  change ((pathFun F).map _ _).obj a ≫ ((pathFun F).map _ _).obj t'.mor ≅
    ((pathFun F).map _ _).obj t.mor ≫ ((pathFun F).map _ _).obj b at x
  let e : a ≫ t'.mor ≅ t.mor ≫ b := ((pathFun F).map _ _).preimageIso
    (eqToIso ((pathFun F).map_comp a t'.mor) ≪≫ x ≪≫ eqToIso ((pathFun F).map_comp t.mor b).symm)
  have he : mapSquare (pathFun F) e = x := Iso.ext (by simp [mapSquare, e])
  have hx : mapCell (pathFun F) (cell e.hom) = cell x.hom :=
    (cell_mapSquare (pathFun F) e).symm.trans (congrArg (fun j => cell j.hom) he)
  refine ⟨⟨a, b, e⟩, rfl, rfl, ?_, ?_, congrArg (fun j => (⟨_, _, j⟩ : Path.Hom _ _)) he⟩
  · have := hF t.src.src t'.tgt.src
    refine congrArg (fun j => (⟨_, _, j⟩ : Path.Hom _ _)) (Iso.ext ((F.map _ _).map_injective
      (eq_of_cell ((congrArg (mapCell F) (cell_mapSquare (source B) e)).trans
        ((congrArg (mapCell (source B')) hx).trans ?_)))))
    exact (cell_mapSquare (source B') x).symm.trans
      ((congrArg (fun z => cell (Path.Hom.iso z).hom) hc).symm.trans (cell_mapSquare F c))
  · have := hF t.src.tgt t'.tgt.tgt
    refine congrArg (fun j => (⟨_, _, j⟩ : Path.Hom _ _)) (Iso.ext ((F.map _ _).map_injective
      (eq_of_cell ((congrArg (mapCell F) (cell_mapSquare (target B) e)).trans
        ((congrArg (mapCell (target B')) hx).trans ?_)))))
    exact (cell_mapSquare (target B') x).symm.trans
      ((congrArg (fun z => cell (Path.Hom.iso z).hom) hd).symm.trans (cell_mapSquare F d))

/-- Squares of equivalences are equal if their sides and their images are. -/
theorem path_square_ext (hF : ∀ x y, (F.map x y).IsEquivalence) {t t' : Path (pathTwoCat B)}
    (h₁ : t.src = t'.src) (h₂ : t.tgt = t'.tgt) (h₃ : mapPath (source B) t = mapPath (source B) t')
    (h₄ : mapPath (target B) t = mapPath (target B) t')
    (h₅ : mapPath (pathFun F) t = mapPath (pathFun F) t') : t = t' := by
  obtain ⟨α, β, ⟨γ, δ, i⟩, h⟩ := t
  obtain ⟨α', β', ⟨γ', δ', i'⟩, h'⟩ := t'
  dsimp only at h₁ h₂
  subst h₁ h₂
  obtain rfl : γ = γ' := eq_of_arr (congrArg (fun x => arr (Path.mor x)) h₃)
  obtain rfl : δ = δ' := eq_of_arr (congrArg (fun x => arr (Path.mor x)) h₄)
  have := hF α.src β.tgt
  obtain rfl : i = i' := Iso.ext ((F.map _ _).map_injective (eq_of_cell
    ((cell_mapSquare F i).symm.trans ((congrArg
      (fun x => cell (Path.Hom.iso (Path.mor x)).hom) h₅).trans (cell_mapSquare F i')))))
  rfl

/-- Squares between squares of equivalences are equal if their sides and their images are. -/
theorem path_square_hom_ext (hF : ∀ x y, (F.map x y).IsEquivalence)
    {q q' : Quiver.Total (Path (pathTwoCat B))}
    (h₁ : mapArr (source (pathTwoCat B)) q = mapArr (source (pathTwoCat B)) q')
    (h₂ : mapArr (target (pathTwoCat B)) q = mapArr (target (pathTwoCat B)) q')
    (h₃ : mapArr (pathFun (source B)) q = mapArr (pathFun (source B)) q')
    (h₄ : mapArr (pathFun (target B)) q = mapArr (pathFun (target B)) q')
    (h₅ : mapArr (pathFun (pathFun F)) q = mapArr (pathFun (pathFun F)) q') : q = q' := by
  obtain ⟨x, y, q⟩ := q
  obtain ⟨x', y', q'⟩ := q'
  obtain rfl : x = x' := path_square_ext hF (congrArg Quiver.Total.left h₁)
    (congrArg Quiver.Total.left h₂) (congrArg Quiver.Total.left h₃) (congrArg Quiver.Total.left h₄)
    (congrArg Quiver.Total.left h₅)
  obtain rfl : y = y' := path_square_ext hF (congrArg Quiver.Total.right h₁)
    (congrArg Quiver.Total.right h₂) (congrArg Quiver.Total.right h₃)
    (congrArg Quiver.Total.right h₄) (congrArg Quiver.Total.right h₅)
  obtain ⟨a, b, i⟩ := q
  obtain ⟨a', b', i'⟩ := q'
  obtain rfl : a = a' := eq_of_arr h₁
  obtain rfl : b = b' := eq_of_arr h₂
  have h := congrArg (fun z => cell (Path.Hom.iso z).hom) (eq_of_arr h₃)
  obtain rfl : i = i' := Iso.ext (ext_src ((cell_mapSquare (source B) i).symm.trans
    (h.trans (cell_mapSquare (source B) i'))))
  rfl

end Supplements.IdentificationSpace
