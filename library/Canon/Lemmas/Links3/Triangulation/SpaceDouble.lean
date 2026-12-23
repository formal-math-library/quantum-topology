/-
The double of a triangulation and the double of its space.
-/
import Canon.Published2.SpaceDouble
import Canon.Published3.Triangulation.DoubleFold

/-!
# The double of a triangulation and the double of its space

## Main statement

* `Published3.exists_homeomorph_spaceDouble`: the space of the double of a gluing is the double of
  the space of the gluing along the free faces, and folding is the same map.
-/

namespace Published3

open Published2

variable {n : ℕ} (G : PartialGluing n)

/-- The points of the free faces, in which the two copies of the space of a gluing agree. -/
def doubleSeam : Set G.space :=
  {x | doubleInclusion G false x = doubleInclusion G true x}

/-- From the double of a gluing to the double of its space. -/
def toSpaceDouble : (doubledGluing G).space → SpaceDouble (doubleSeam G) :=
  Quot.lift (fun p => (cond p.1.2 (.inr _) (.inl _) : G.space → SpaceDouble (doubleSeam G))
    (Quot.mk _ ⟨p.1.1, p.2⟩)) (by
    rintro ⟨⟨t, i⟩, x⟩ ⟨⟨u, j⟩, y⟩ ⟨a, hx, hu, hy⟩
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · have e := doubledPairing_of_none G h i
      simp only [doubledGluing, e, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq] at hu hy
      obtain ⟨rfl, rfl⟩ := hu
      obtain rfl : y = x := Subtype.ext (funext hy)
      have e := doubledPairing_of_none G h false
      have hs : (.inl _ (Quot.mk _ ⟨t, y⟩) : SpaceDouble (doubleSeam G)) =
          .inr _ (Quot.mk _ ⟨t, y⟩) :=
        Quot.sound ⟨_, Quot.sound ⟨a, hx, by simp only [doubledGluing, e, Bool.not_false],
          fun c => by simp only [doubledGluing, e, Equiv.Perm.coe_one, id_eq]⟩, rfl, rfl⟩
      cases i
      exacts [hs, hs.symm]
    · have e := doubledPairing_of_some G h i
      simp only [doubledGluing, e, Prod.mk.injEq] at hu hy
      obtain ⟨hu, rfl⟩ := hu
      have hs : (Quot.mk G.Glued ⟨t, x⟩ : G.space) = Quot.mk G.Glued ⟨u, y⟩ :=
        Quot.sound ⟨a, g, σ, h, hx, hu, hy⟩
      simp only [hs])

/-- **The space of the double of a gluing is the double of the space of the gluing** along the free
faces: the two copies correspond, and so do the foldings. -/
theorem exists_homeomorph_spaceDouble :
    ∃ e : SpaceDouble (doubleSeam G) ≃ₜ (doubledGluing G).space,
      (∀ x, e (.inl _ x) = doubleInclusion G false x) ∧
        (∀ x, e (.inr _ x) = doubleInclusion G true x) ∧
          ∀ p, doubleFold G (e p) = SpaceDouble.fold _ p := by
  refine ⟨{
    toFun := Quot.lift (Sum.elim (doubleInclusion G false) (doubleInclusion G true)) ?_
    invFun := toSpaceDouble G
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun x => rfl, fun x => rfl, ?_⟩
  · rintro _ _ ⟨x, hx, rfl, rfl⟩
    exact hx
  · rintro ⟨x | x⟩ <;> induction x using Quot.ind <;> rfl
  · rintro ⟨⟨t, _ | _⟩, x⟩ <;> rfl
  · exact continuous_quot_lift _ (continuous_sumElim.2 ⟨map_continuous _, map_continuous _⟩)
  · refine continuous_quot_lift _ (continuous_sigma fun ⟨t, i⟩ => ?_)
    have h := continuous_quot_mk (r := G.Glued) |>.comp
      (continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)) (i := t))
    cases i
    exacts [(continuous_quot_mk.comp continuous_inl).comp h,
      (continuous_quot_mk.comp continuous_inr).comp h]
  · rintro ⟨x | x⟩ <;> induction x using Quot.ind <;> rfl

end Published3
