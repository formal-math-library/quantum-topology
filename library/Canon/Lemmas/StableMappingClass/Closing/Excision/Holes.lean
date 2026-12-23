/-
The map from one cone to the product of the cones of several projections.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Exact

/-!
# One cone against one cone for each hole

For maps `a : X → Z`, `c : Y → Z` and projections `f k : X → Y` over `Z`, the cone of `a` maps to
the product of copies of the cone of `c`.  Being a quasi-isomorphism passes along
quasi-isomorphisms of the three complexes and through short exact sequences.
-/

noncomputable section

namespace StableMappingClass.Closing.Cx

variable {ι : Type}

/-- The cone of `a` mapped by each projection to the cone of `c`. -/
def holesMap {X Y Z : Cx} (a : Hom X Z) (c : Hom Y Z) (f : ι → Hom X Y)
    (h : ∀ k x, c.f ((f k).f x) = a.f x) : Hom (cone a) (pi fun _ : ι => cone c) where
  f := AddMonoidHom.pi fun k => (coneMap (F := a) (F' := c) (f k) (Hom.id Z) (h k)).f
  comm x := funext fun k => (coneMap (F := a) (F' := c) (f k) (Hom.id Z) (h k)).comm x

variable {X Y Z X' Y' Z' : Cx} {a : Hom X Z} {c : Hom Y Z} {f : ι → Hom X Y}
  {h : ∀ k x, c.f ((f k).f x) = a.f x} {a' : Hom X' Z'} {c' : Hom Y' Z'} {f' : ι → Hom X' Y'}
  {h' : ∀ k x, c'.f ((f' k).f x) = a'.f x}

/-- Quasi-isomorphisms of the three complexes preserve being a quasi-isomorphism. -/
theorem holesMap_qis_iff {x : Hom X X'} {y : Hom Y Y'} {z : Hom Z Z'}
    (hax : ∀ u, a'.f (x.f u) = z.f (a.f u)) (hcy : ∀ u, c'.f (y.f u) = z.f (c.f u))
    (hfx : ∀ k u, (f' k).f (x.f u) = y.f ((f k).f u)) (hx : Qis x) (hy : Qis y) (hz : Qis z) :
    Qis (holesMap a c f h) ↔ Qis (holesMap a' c' f' h') := by
  have hs : ∀ u, (holesMap a' c' f' h').f ((coneMap (F := a) (F' := a') x z hax).f u) =
      (piMap fun _ : ι => coneMap (F := c) (F' := c') y z hcy).f ((holesMap a c f h).f u) :=
    fun u => funext fun k => Prod.ext (hfx k u.1) rfl
  have h1 : Qis (coneMap (F := a) (F' := a') x z hax) := Qis.coneMap hax hx hz
  have h2 : Qis (piMap fun _ : ι => coneMap (F := c) (F' := c') y z hcy) :=
    Qis.pi fun _ => Qis.coneMap hcy hy hz
  exact ⟨Qis.of_square' hs h1 h2, Qis.of_square hs h1 h2⟩

/-- A short exact sequence of the three complexes with quasi-isomorphisms at the ends gives one
in the middle. -/
theorem holesMap_qis_of_shortExact {X'' Y'' Z'' : Cx} {a'' : Hom X'' Z''} {c'' : Hom Y'' Z''}
    {f'' : ι → Hom X'' Y''} {h'' : ∀ k x, c''.f ((f'' k).f x) = a''.f x}
    {iX : Hom X' X} {πX : Hom X X''} {iY : Hom Y' Y} {πY : Hom Y Y''} {iZ : Hom Z' Z}
    {πZ : Hom Z Z''} (hX : ShortExact iX πX) (hY : ShortExact iY πY) (hZ : ShortExact iZ πZ)
    (hai : ∀ u, a.f (iX.f u) = iZ.f (a'.f u)) (haπ : ∀ u, a''.f (πX.f u) = πZ.f (a.f u))
    (hci : ∀ u, c.f (iY.f u) = iZ.f (c'.f u)) (hcπ : ∀ u, c''.f (πY.f u) = πZ.f (c.f u))
    (hfi : ∀ k u, (f k).f (iX.f u) = iY.f ((f' k).f u))
    (hfπ : ∀ k u, (f'' k).f (πX.f u) = πY.f ((f k).f u))
    (h1 : Qis (holesMap a' c' f' h')) (h3 : Qis (holesMap a'' c'' f'' h'')) :
    Qis (holesMap a c f h) :=
  ShortExact.qis
    (hX.cone hZ (a := a') (b := a) (c := a'') hai haπ)
    (ShortExact.pi fun _ : ι => hY.cone hZ (a := c') (b := c) (c := c'') hci hcπ)
    (a := holesMap a' c' f' h') (b := holesMap a c f h) (c := holesMap a'' c'' f'' h'')
    (fun u => funext fun k => Prod.ext (hfi k u.1) rfl)
    (fun u => funext fun k => Prod.ext (hfπ k u.1) rfl) h1 h3

end StableMappingClass.Closing.Cx
