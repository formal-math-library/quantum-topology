import Canon.DerivedGeometry.DG.KoszulSign

/-!
# Maps of pointed finite sets with scalars

A map of pointed finite sets together with a scalar at each point of its target acts on tuples of
modules: an output is multiplied by its scalar.  In a composite the scalars of the first map are
multiplied along the fibres of the second.

## Main definitions

* `SatakeTheory.pushScalars f c`: the products of scalars over the fibres of a pointed map.
* `SatakeTheory.ScaledSet K`: the pointed finite sets, with these maps.
-/

universe w v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace SatakeTheory

variable {K : Type v} [CommMonoid K] {p q r : ℕ}

/-- The products of scalars over the fibres of a pointed map. -/
def pushScalars (f : Fin p → Option (Fin q)) (c : Fin p → K) (j : Fin q) : K :=
  ∏ i ∈ fibre f j, c i

@[simp]
theorem pushScalars_one (f : Fin p → Option (Fin q)) : pushScalars f (1 : Fin p → K) = 1 :=
  funext fun _ => Finset.prod_const_one

@[simp]
theorem pushScalars_mul (f : Fin p → Option (Fin q)) (c d : Fin p → K) :
    pushScalars f (c * d) = pushScalars f c * pushScalars f d :=
  funext fun _ => Finset.prod_mul_distrib

@[simp]
theorem pushScalars_some (c : Fin p → K) : pushScalars some c = c := by
  funext j
  rw [pushScalars, show fibre (some : Fin p → _) j = {j} from Finset.ext fun i => by simp,
    Finset.prod_singleton]

/-- Scalars are multiplied along a composite in two steps. -/
theorem pushScalars_bind (f : Fin p → Option (Fin q)) (g : Fin q → Option (Fin r)) (c : Fin p → K) :
    pushScalars (fun i => (f i).bind g) c = pushScalars g (pushScalars f c) := by
  funext l
  simp only [pushScalars]
  rw [← Finset.prod_biUnion]
  · refine Finset.prod_congr (Finset.ext fun i => ?_) fun _ _ => rfl
    simp [Option.bind_eq_some_iff, and_comm]
  · intro j _ j' _ hjj
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha ha'
    rw [mem_fibre] at ha ha'
    exact hjj (Option.some_injective _ (ha.symm.trans ha'))

/-- The pointed finite sets, for maps with scalars in `K`. -/
structure ScaledSet (K : Type v) : Type w where
  /-- The pointed finite set. -/
  index : FinPtd.{w}

namespace ScaledSet

/-- A pointed map with a scalar at each point of its target. -/
@[ext]
structure Hom (X Y : ScaledSet.{w} K) : Type v where
  /-- The pointed map. -/
  map : X.index ⟶ Y.index
  /-- The scalars. -/
  scalar : Fin Y.index.card → K

instance : Category.{v} (ScaledSet.{w} K) where
  Hom := Hom
  id X := ⟨𝟙 X.index, 1⟩
  comp f g := ⟨f.map ≫ g.map, pushScalars g.map f.scalar * g.scalar⟩
  id_comp f := Hom.ext (Category.id_comp _) (by simp)
  comp_id {X Y} f := Hom.ext (Category.comp_id _)
    ((mul_one _).trans (pushScalars_some f.scalar))
  assoc f g h := Hom.ext (Category.assoc _ _ _) (by
    simp only [pushScalars_mul, mul_assoc]
    exact congrArg (· * _) (pushScalars_bind g.map h.map f.scalar).symm)

/-- The pointed finite sets below maps with scalars. -/
def forget (K : Type v) [CommMonoid K] : ScaledSet.{w} K ⥤ FinPtd.{w} where
  obj X := X.index
  map f := f.map

end ScaledSet

/-- A tuple of scalars continued by ones. -/
def extendScalars (c : Fin p → K) (n : ℕ) : K :=
  if h : n < p then c ⟨n, h⟩ else 1

theorem extendScalars_val (c : Fin p → K) (i : Fin p) : extendScalars c i = c i :=
  dif_pos i.2

theorem extendScalars_mul (c d : Fin p → K) (n : ℕ) :
    extendScalars (c * d) n = extendScalars c n * extendScalars d n := by
  by_cases h : n < p <;> simp [extendScalars, h]

theorem extendScalars_one (n : ℕ) : extendScalars (1 : Fin p → K) n = 1 :=
  dite_eq_right_iff.2 fun _ => rfl

/-- Products over the fibres of one map, read as a map of equal sets. -/
theorem pushScalars_extendScalars {p' q' : ℕ} {f : Fin p → Option (Fin q)}
    {f' : Fin p' → Option (Fin q')}
    (h : (⟨p, q, f⟩ : Σ p q : ℕ, (Fin p → Option (Fin q))) = ⟨p', q', f'⟩) (c : Fin p' → K) :
    (pushScalars f fun i => extendScalars c i) =
      fun j : Fin q => extendScalars (pushScalars f' c) j := by
  cases h
  simp only [extendScalars_val]

end SatakeTheory
