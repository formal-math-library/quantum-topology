import Canon.AlgebraicTopology.TQFT.ModularFunctor.Verlinde.MeridianLongitude
import Canon.Lemmas.Virtual.ExampleLinks

/-!
# The meridian and the longitude of the torus: the two definitions agree

The meridian of the torus `Circle × Circle` is defined twice: as the map `torusMeridian` from the
circle, and as the periodic curve `Virtual.Witnesses.torusMeridian` on the real line. The curve is
the map in the angle of the circle, and it determines the map. The same holds for the longitude.

## Main results

* `SharedLemmasB.TorusMeridian.eq_torusMeridian_iff`: the meridian is the map from the circle whose
  values in the angle are those of the curve.
* `SharedLemmasB.TorusMeridian.eq_torusLongitude_iff`: the same for the longitude.
-/

namespace SharedLemmasB.TorusMeridian

/-- A map from the circle to the torus is the meridian exactly when, as a function of the angle, it
is the curve `Virtual.Witnesses.torusMeridian`. -/
theorem eq_torusMeridian_iff (f : C(Circle, Circle × Circle)) :
    f = torusMeridian ↔ ∀ t : ℝ, f (Circle.exp t) = Virtual.Witnesses.torusMeridian t :=
  ⟨fun h _ => h ▸ rfl, fun h => ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact h t⟩

/-- A map from the circle to the torus is the longitude exactly when, as a function of the angle,
it is the curve `Virtual.Witnesses.torusLongitude`. -/
theorem eq_torusLongitude_iff (f : C(Circle, Circle × Circle)) :
    f = torusLongitude ↔ ∀ t : ℝ, f (Circle.exp t) = Virtual.Witnesses.torusLongitude t :=
  ⟨fun h _ => h ▸ rfl, fun h => ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact h t⟩

end SharedLemmasB.TorusMeridian
