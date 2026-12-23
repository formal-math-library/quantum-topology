import Canon.Lemmas.Supergeometry.TwistSheaf
import Canon.Supergeometry.EuclideanFieldTheory.Bordism.Spinors

/-!
# Harmonic spinors in a frame

## Main results

* `RefinedNotions.HarmonicSpinor.exists_of_local`: harmonic spinors can be prescribed locally.
* `RefinedNotions.HarmonicSpinor.bijective_coords`: the harmonic spinors over an open set with a frame
  are the tuples of even functions.
-/

open TopologicalSpace

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily
open SuperCommAlgebra (OddIsometry)

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U V : Opens S.space} {k : ℕ}

namespace HarmonicSpinor

/-- The value of a harmonic spinor in another spin frame. -/
theorem coeff_of_eq (ψ : HarmonicSpinor Y U) {f : Hom T S} {f' : Hom T' S}
    {φ : Isometry f (line T) Y} {φ' : Isometry f' (line T') Y} {r : Hom T' T}
    {g : OddIsometry (T'.functions ⊤)} (hr : f' = f.comp r)
    (hφ' : φ'.map = φ.map.comp (oddLineMap r g)) (h : ⊤ ≤ Opens.comap f.toContinuousMap U)
    (h' : ⊤ ≤ Opens.comap f'.toContinuousMap U) :
    (ψ.coeff φ' h' : T'.functions ⊤) = g.sign * r.onGlobal (ψ.coeff φ h) := by
  subst hr
  obtain rfl : φ' = φ.comp (lineIsometry r g) := Isometry.ext hφ'
  exact (ψ.coeff_comp φ (lineIsometry r g) h).trans (congrArg (· * _) (sign_lineIsometry r g))

theorem coeff_comp_one (ψ : HarmonicSpinor Y U) {f : Hom T S} (φ : Isometry f (line T) Y)
    (r : Hom T' T) (h : ⊤ ≤ Opens.comap f.toContinuousMap U)
    (h' : ⊤ ≤ Opens.comap (f.comp r).toContinuousMap U) :
    (ψ.coeff (φ.comp (lineIsometry r 1)) h' : T'.functions ⊤) = r.onGlobal (ψ.coeff φ h) :=
  (ψ.coeff_of_eq rfl rfl h h').trans (one_mul _)

/-- A harmonic spinor over `U` can be prescribed in spin frames: if the values are even, unique and
follow the changes of spin frames, and if each spin frame over `U` has a value near each point, then
they come from a harmonic spinor. -/
theorem exists_of_local
    (V : ∀ {T : Supermanifold.{u}} {f : Hom T S}, Isometry f (line T) Y → T.functions ⊤ → Prop)
    (hp : ∀ {T : Supermanifold.{u}} {f : Hom T S} {φ : Isometry f (line T) Y} {b : T.functions ⊤},
      V φ b → (T.functions ⊤).parity b = b)
    (hu : ∀ {T : Supermanifold.{u}} {f : Hom T S} {φ : Isometry f (line T) Y}
      {b b' : T.functions ⊤}, V φ b → V φ b' → b = b')
    (hc : ∀ {T T' : Supermanifold.{u}} {f : Hom T S} {f' : Hom T' S} {φ : Isometry f (line T) Y}
      {φ' : Isometry f' (line T') Y} {r : Hom T' T} {g : OddIsometry (T'.functions ⊤)}
      {b : T.functions ⊤}, f' = f.comp r → φ'.map = φ.map.comp (oddLineMap r g) → V φ b →
        V φ' (g.sign * r.onGlobal b))
    (hl : ∀ {T : Supermanifold.{u}} {f : Hom T S} (φ : Isometry f (line T) Y),
      ⊤ ≤ Opens.comap f.toContinuousMap U → ∀ t : T.space,
        ∃ W : Opens T.space, t ∈ W ∧ ∃ b, V (φ.comp (lineIsometry (T.incl W) 1)) b) :
    ∃ ψ : HarmonicSpinor Y U, ∀ {T : Supermanifold.{u}} {f : Hom T S} {φ : Isometry f (line T) Y}
      {b : T.functions ⊤} (h : ⊤ ≤ Opens.comap f.toContinuousMap U), V φ b →
        (ψ.coeff φ h : T.functions ⊤) = b := by
  have hc' {T T' T'' : Supermanifold.{u}} {f : Hom T S} {φ : Isometry f (line T) Y} {i : Hom T' T}
      {j : Hom T'' T'} {l : Hom T'' T} (h : i.comp j = l) {b}
      (hb : V (φ.comp (lineIsometry i 1)) b) :
      V (φ.comp (lineIsometry l 1)) (j.onGlobal b) := by
    subst h
    have := hc (φ' := φ.comp (lineIsometry (i.comp j) 1)) (r := j) (g := 1) rfl
      ((comp_oddLineMap_one φ.map i 1 j).trans (by rw [OddIsometry.map_identity]; rfl)).symm hb
    rwa [OddIsometry.sign_one, one_mul] at this
  have key {T : Supermanifold.{u}} {f : Hom T S} (φ : Isometry f (line T) Y)
      (hφ : ⊤ ≤ Opens.comap f.toContinuousMap U) :
      ∃ b : T.functions ⊤, ∀ {R : Supermanifold.{u}} (r : Hom R T) (b' : R.functions ⊤),
        V (φ.comp (lineIsometry r 1)) b' → r.onGlobal b = b' := by
    choose W hW b hb using hl φ hφ
    obtain ⟨c, hc, -⟩ := existsUnique_onGlobal_incl (fun t => ⟨t, hW t⟩) b fun t t' =>
      hu (hc' (incl_comp_inclusion _) (hb t)) (hc' (incl_comp_inclusion _) (hb t'))
    refine ⟨c, fun {R} f b' hb' => eq_of_onGlobal_incl fun x => ?_⟩
    let O := Opens.comap f.toContinuousMap (W (f.toContinuousMap x))
    let f₁ : Hom (R.sub O) (T.sub (W (f.toContinuousMap x))) :=
      (f.comp (R.incl O)).lift fun y => y.2
    have e : (T.incl (W (f.toContinuousMap x))).comp f₁ = f.comp (R.incl O) := incl_comp_lift _ _
    refine ⟨O, hW _, ?_⟩
    rw [← Hom.onGlobal_comp_apply, ← e, Hom.onGlobal_comp_apply, hc]
    exact hu (hc' e (hb _)) (hc' rfl hb')
  choose B hB using @key
  have hpar {T : Supermanifold.{u}} {f : Hom T S} (φ : Isometry f (line T) Y)
      (hφ : ⊤ ≤ Opens.comap f.toContinuousMap U) : (T.functions ⊤).parity (B φ hφ) = B φ hφ :=
    eq_of_onGlobal_incl fun t => by
      obtain ⟨W, ht, b, hb⟩ := hl φ hφ t
      refine ⟨W, ht, ((T.incl W).onGlobal.map_parity _).trans ?_⟩
      rw [hB φ hφ _ _ hb, hp hb]
  refine ⟨⟨fun φ h => ⟨B φ h, hpar φ h⟩, fun {T T' f r} φ e hφ => ?_⟩, fun {T f φ b} hφ h => ?_⟩
  · obtain ⟨g, rfl⟩ := exists_eq_lineIsometry e
    refine eq_of_onGlobal_incl fun t => ?_
    obtain ⟨W, ht, b, hb⟩ := hl φ hφ (r.toContinuousMap t)
    let O := Opens.comap r.toContinuousMap W
    let f₁ : Hom (T'.sub O) (T.sub W) := (r.comp (T'.incl O)).lift fun y => y.2
    have e : (T.incl W).comp f₁ = r.comp (T'.incl O) := incl_comp_lift _ _
    have hm : ((φ.comp (lineIsometry r g)).comp (lineIsometry (T'.incl O) 1)).map =
        (φ.comp (lineIsometry (T.incl W) 1)).map.comp
          (oddLineMap f₁ (g.map (T'.incl O).onGlobal)) := by
      have e₁ : (oddLineMap (T.incl W) 1).comp (oddLineMap f₁ (g.map (T'.incl O).onGlobal)) =
          oddLineMap (r.comp (T'.incl O)) (g.map (T'.incl O).onGlobal) := by
        rw [oddLineMap_comp, OddIsometry.map_identity, one_mul, e]
      exact (comp_oddLineMap_one φ.map r g _).trans (congrArg φ.map.comp e₁.symm)
    refine ⟨O, ht, (hB _ _ (T'.incl O) _ (hc (congrArg f.comp e.symm) hm hb)).trans ?_⟩
    rw [sign_lineIsometry]
    refine Eq.trans ?_ (map_mul (T'.incl O).onGlobal.toAlgHom _ _).symm
    refine congrArg₂ (· * ·) rfl ?_
    rw [← hB φ hφ _ _ hb, ← Hom.onGlobal_comp_apply, e, Hom.onGlobal_comp_apply]
  · have := hB φ hφ (.id T) _ (hc (φ' := φ.comp (lineIsometry (.id T) 1)) (g := 1) rfl rfl h)
    rwa [OddIsometry.sign_one, one_mul, Hom.onGlobal_id_apply, Hom.onGlobal_id_apply] at this

/-- The values in spin frames of the harmonic spinor with the values `a i` in the members of the
frame `φ₀`. -/
inductive FrameValue {P : Supermanifold.{u}} (φ₀ : Y.Frame P k)
    (a : Fin k → evenElements (P.functions ⊤)) :
    ∀ {T : Supermanifold.{u}} {f : Hom T S}, Isometry f (line T) Y → T.functions ⊤ → Prop
  | mk {T : Supermanifold.{u}} {f : Hom T S} {φ : Isometry f (line T) Y} (i : Fin k) {r : Hom T P}
      {g : OddIsometry (T.functions ⊤)} (hf : f = φ₀.base.comp r)
      (h : φ.map = (φ₀.map i).map.comp (oddLineMap r g)) :
      FrameValue φ₀ a φ (g.sign * r.onGlobal (a i))

/-- Near each point a spin frame is a member of a given frame composed with an isometry of the odd
line. -/
theorem exists_eq_comp (φ₀ : Y.Frame (S.sub U) k) (hb : φ₀.base = S.incl U) {f : Hom T S}
    (φ : Isometry f (line T) Y) (h : ⊤ ≤ Opens.comap f.toContinuousMap U) (t : T.space) :
    ∃ W : Opens T.space, t ∈ W ∧ ∃ (i : Fin k) (r : Hom (T.sub W) (S.sub U))
      (g : OddIsometry ((T.sub W).functions ⊤)), f.comp (T.incl W) = φ₀.base.comp r ∧
        (φ.comp (lineIsometry (T.incl W) 1)).map = (φ₀.map i).map.comp (oddLineMap r g) := by
  let r : Hom T (S.sub U) := f.lift fun _ => h trivial
  have hr : f = φ₀.base.comp r := hb ▸ (incl_comp_lift f _).symm
  obtain ⟨i, hi, -⟩ := φ₀.2 (r.toContinuousMap t) (φ.map.toContinuousMap t)
    ((congrArg (fun k : Hom (oddLine T) S => k.toContinuousMap t) φ.proj_comp).trans
      (congrArg (fun k : Hom T S => k.toContinuousMap t) hr))
  obtain ⟨W, ht, H⟩ := (φ₀.map i).exists_comp_eq φ hr hi.symm
  obtain ⟨g, hg⟩ := H W le_rfl
  exact ⟨W, ht, i, r.comp (T.incl W), g, congrArg (Hom.comp · (T.incl W)) hr, hg⟩

/-- The harmonic spinors over an open set with a frame are the tuples of even functions on this
set. -/
theorem bijective_coords (φ₀ : Y.Frame (S.sub U) k) (hb : φ₀.base = S.incl U) (h : φ₀.IsOver U) :
    Function.Bijective fun (ψ : HarmonicSpinor Y U) i => ψ.coeff (φ₀.map i) h := by
  constructor
  · intro ψ ψ' e
    refine ext fun {T f} φ hφ => Subtype.ext (eq_of_onGlobal_incl fun t => ?_)
    obtain ⟨W, ht, i, r, g, hr, hg⟩ := exists_eq_comp φ₀ hb φ hφ t
    have hW : ⊤ ≤ Opens.comap (f.comp (T.incl W)).toContinuousMap U :=
      fun t _ => hφ (x := t.1) trivial
    refine ⟨W, ht, ?_⟩
    rw [← ψ.coeff_comp_one φ _ hφ hW, ← ψ'.coeff_comp_one φ _ hφ hW, ψ.coeff_of_eq hr hg h hW,
      ψ'.coeff_of_eq hr hg h hW]
    exact congrArg (fun a : evenElements _ => g.sign * r.onGlobal a) (congrFun e i)
  · intro a
    have hi {T : Supermanifold.{u}} {f : Hom T S} {r r' : Hom T (S.sub U)}
        (hr : f = φ₀.base.comp r) (hr' : f = φ₀.base.comp r') : r = r' :=
      incl_comp_injective (hb ▸ hr.symm.trans hr')
    obtain ⟨ψ, hψ⟩ := exists_of_local (U := U) (FrameValue φ₀ a)
      (by
        rintro _ _ _ _ ⟨i, hf, h⟩
        rename_i r g
        rw [map_mul, g.parity_sign, ← r.onGlobal.map_parity, (a i).2])
      (by
        rintro T _ _ _ _ ⟨i, hf, h⟩ ⟨i', hf', h'⟩
        rename_i r g r' g'
        obtain rfl := hi hf hf'
        refine eq_of_onGlobal_incl fun t => ⟨⊤, trivial, ?_⟩
        have e : (φ₀.map i).map.toContinuousMap (r.toContinuousMap t) =
            (φ₀.map i').map.toContinuousMap (r.toContinuousMap t) :=
          congrArg (fun k : Hom (oddLine T) Y.total => k.toContinuousMap t) (h.symm.trans h')
        obtain rfl : i = i' := (φ₀.2 _ _ (congrArg (fun k : Hom (oddLine (S.sub U)) S =>
          k.toContinuousMap (r.toContinuousMap t)) (φ₀.map i').proj_comp)).unique e rfl
        rw [(φ₀.map i).cancel (h.symm.trans h')])
      (by
        rintro T T' f _ φ φ' r g _ rfl hφ' ⟨i, hf, h⟩
        rename_i r' g'
        have e : (g'.map r.onGlobal * g).sign * (r'.comp r).onGlobal (a i) =
            g.sign * r.onGlobal (g'.sign * r'.onGlobal (a i)) := by
          rw [OddIsometry.sign_mul, (T'.functions ⊤).even_comm _ _ (g'.map r.onGlobal).parity_sign,
            mul_assoc, Hom.onGlobal_comp_apply]
          exact congrArg _ (map_mul r.onGlobal.toAlgHom _ _).symm
        exact e ▸ .mk i (congrArg (Hom.comp · r) hf) (hφ'.trans ((congrArg (Hom.comp · _) h).trans
          (congrArg (φ₀.map i).map.comp (oddLineMap_comp _ _ _ _)))))
      fun {T f} φ hφ t => by
        obtain ⟨W, ht, i, r, g, hr, hg⟩ := exists_eq_comp φ₀ hb φ hφ t
        exact ⟨W, ht, _, .mk i hr hg⟩
    refine ⟨ψ, funext fun i => Subtype.ext ((hψ h (.mk i (r := .id _) (g := 1) rfl ?_)).trans ?_)⟩
    · rw [oddLineMap_id]
      rfl
    · rw [OddIsometry.sign_one, one_mul, Hom.onGlobal_id_apply]

end HarmonicSpinor

end RefinedNotions

end
