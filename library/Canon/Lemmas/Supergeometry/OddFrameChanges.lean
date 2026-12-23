import Canon.Lemmas.Supergeometry.OddLocalFrames
import Canon.Lemmas.Supergeometry.TwistedProduct

/-!
# Changes of frames of a family of odd lines

## Main results

* `Supermanifold.OddFamily.Frame.IsChange.trans`: the changes of frames compose.
* `Supermanifold.OddFamily.Frame.IsChange.unique`: a change of frames is determined by the frames.
* `Supermanifold.OddFamily.twistFactor_mul`: their factors in the twist multiply.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {R S T T' T'' : Supermanifold.{u}}

namespace OddFamily

variable {Y : OddFamily S} {k k' : ℕ} {n : ℤ}

/-- The factor by which a permutation and isometries of odd lines act on the twist `T^n`. -/
def twistFactor {A : SuperCommAlgebra.{u}} (n : ℤ) (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry A) : A :=
  (((Equiv.Perm.sign σ : ℤ) : A) * (List.ofFn fun i => (g i).sign).prod) ^ n.natAbs

theorem map_twistFactor {A B : SuperCommAlgebra.{u}} (f : SuperCommAlgebra.Hom A B)
    (σ : Equiv.Perm (Fin k)) (g : Fin k → OddIsometry A) :
    f (twistFactor n σ g) = twistFactor n σ fun i => (g i).map f := by
  refine (map_pow f.toAlgHom _ _).trans (congrArg (· ^ n.natAbs) ((map_mul f.toAlgHom _ _).trans
    (congrArg₂ (· * ·) (map_intCast f.toAlgHom _) ((map_list_prod f.toAlgHom _).trans ?_))))
  rw [List.map_ofFn]
  rfl

theorem twistFactor_one {A : SuperCommAlgebra.{u}} :
    twistFactor n (1 : Equiv.Perm (Fin k)) (fun _ => (1 : OddIsometry A)) = 1 := by
  simp [twistFactor]

theorem twistFactor_mul {A : SuperCommAlgebra.{u}} (σ σ' : Equiv.Perm (Fin k))
    (g g' : Fin k → OddIsometry A) : twistFactor n (σ' * σ) (fun i => g' (σ i) * g i) =
      twistFactor n σ g * twistFactor n σ' g' := by
  have hc (g : OddIsometry A) (z : A) : Commute g.sign z := A.even_comm _ z g.parity_sign
  have hp (g : Fin k → OddIsometry A) (z : A) : Commute (List.ofFn fun i => (g i).sign).prod z :=
    (List.commute_prod_ofFn fun i => (hc (g i) z).symm).symm
  have hi (m : ℤ) (z : A) : Commute (m : A) z := Int.cast_commute m z
  have e : (List.ofFn fun i => (g' (σ i)).sign).prod = (List.ofFn fun i => (g' i).sign).prod := by
    simpa using SuperCommAlgebra.prod_ofFn_comp_perm (n := 0) σ (y := fun i => (g' i).sign)
      fun i => by simp [(g' i).parity_sign]
  have e₁ : (List.ofFn fun i => (g' (σ i) * g i).sign).prod =
      (List.ofFn fun i => (g i).sign).prod * (List.ofFn fun i => (g' i).sign).prod :=
    (SuperCommAlgebra.prod_ofFn_mul_of_commute _ _ fun i => hc _).trans
      ((congrArg (· * _) e).trans (hp g' _).eq)
  have k {a a' P P' : A} (h : ∀ z, Commute a' z) : a' * a * (P * P') = a * P * (a' * P') := by
    rw [(h a).eq, mul_assoc, mul_assoc, ← mul_assoc a' P, (h P).eq, mul_assoc]
  rw [twistFactor, e₁, map_mul, Units.val_mul, Int.cast_mul, k (hi _)]
  exact Commute.mul_pow ((hi _ _).mul_left (hp g _)) _

theorem twistFactor_of_even {A : SuperCommAlgebra.{u}} (hn : Even n) (σ : Equiv.Perm (Fin k))
    (g : Fin k → OddIsometry A) : twistFactor n σ g = 1 := by
  have h : ∀ i z, Commute (g i).sign z := fun i z => A.even_comm _ z (g i).parity_sign
  have h₂ : (List.ofFn fun i => (g i).sign).prod ^ 2 = 1 := by
    rw [← SuperCommAlgebra.prod_ofFn_pow_of_commute _ h]
    simp [pow_two, (g _).sign_mul_sign]
  have h₃ : ((Equiv.Perm.sign σ : ℤ) : A) ^ 2 = 1 := by
    rw [pow_two, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  obtain ⟨m, hm⟩ := Int.natAbs_even.2 hn
  rw [twistFactor, hm, ← two_mul, pow_mul, (Int.cast_commute _ _).mul_pow, h₂, h₃, one_mul, one_pow]

namespace Frame

variable {φ : Y.Frame T k} {φ' : Y.Frame T' k} {φ'' : Y.Frame T'' k} {r : Hom T' T}
  {σ σ' : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T'.functions ⊤)}

theorem IsChange.trans (h : IsChange φ φ' r σ g) {r' : Hom T'' T'}
    {g' : Fin k → OddIsometry (T''.functions ⊤)} (h' : IsChange φ' φ'' r' σ' g') :
    IsChange φ φ'' (r.comp r') (σ * σ') fun i => (g (σ' i)).map r'.onGlobal * g' i := by
  refine ⟨h'.1.trans (congrArg (Hom.comp · r') h.1), fun i => (h'.2 i).trans ?_⟩
  exact (congrArg (Hom.comp · (oddLineMap r' (g' i))) (h.2 (σ' i))).trans
    (congrArg (φ.map _).map.comp (oddLineMap_comp _ _ _ _))

theorem isChange_comp (φ : Y.Frame T k) (r : Hom T' T) : IsChange φ (φ.comp r) r 1 fun _ => 1 :=
  ⟨rfl, fun _ => rfl⟩

/-- A change over a composite of maps of parameters is a change of the pulled back frame. -/
theorem IsChange.of_comp {i : Hom R T} {f : Hom T' R} (h : IsChange φ φ' (i.comp f) σ g) :
    IsChange (φ.comp i) φ' f σ g := by
  refine ⟨h.1, fun j => (h.2 j).trans ?_⟩
  have e : (oddLineMap i 1).comp (oddLineMap f (g j)) = oddLineMap (i.comp f) (g j) := by
    rw [oddLineMap_comp, OddIsometry.map_identity, one_mul]
  exact congrArg (φ.map (σ j)).map.comp e.symm

theorem IsChange.comp (h : IsChange φ φ' r σ g) (r' : Hom T'' T') :
    IsChange φ (φ'.comp r') (r.comp r') σ fun i => (g i).map r'.onGlobal := by
  have := h.trans (isChange_comp φ' r')
  simpa only [mul_one, Equiv.Perm.one_apply] using this

theorem IsChange.unique (h : IsChange φ φ' r σ g) {g' : Fin k → OddIsometry (T'.functions ⊤)}
    (h' : IsChange φ φ' r σ' g') (t : T'.space) : σ = σ' ∧ g = g' := by
  obtain rfl : σ = σ' := Equiv.ext fun i => by
    have e : (φ.map (σ i)).map.toContinuousMap (r.toContinuousMap t) =
        (φ.map (σ' i)).map.toContinuousMap (r.toContinuousMap t) :=
      congrArg (fun k : Hom (oddLine T') Y.total => k.toContinuousMap t)
        ((h.2 i).symm.trans (h'.2 i))
    exact (φ.2 _ _ (congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap
      (r.toContinuousMap t)) (φ.map (σ' i)).proj_comp)).unique e rfl
  exact ⟨rfl, funext fun i => (φ.map (σ i)).cancel ((h.2 i).symm.trans (h'.2 i))⟩

theorem IsChange.twistFactor_eq (h : IsChange φ φ' r σ g)
    {g' : Fin k → OddIsometry (T'.functions ⊤)} (h' : IsChange φ φ' r σ' g') :
    twistFactor n σ g = twistFactor n σ' g' :=
  eq_of_onGlobal_incl fun t => by
    obtain ⟨rfl, rfl⟩ := h.unique h' t
    exact ⟨⊤, trivial, rfl⟩

theorem comp_comp (φ : Y.Frame T k) (f : Hom T' T) (f' : Hom T'' T') :
    (φ.comp f).comp f' = φ.comp (f.comp f') :=
  Subtype.ext <| Sigma.ext rfl <| heq_of_eq <| funext fun i => Isometry.ext <|
    congrArg (φ.map i).map.comp ((oddLineMap_comp _ _ _ _).trans
      (congrArg _ ((mul_one _).trans (OddIsometry.map_identity _))))

end Frame

end OddFamily

end Supermanifold

end
