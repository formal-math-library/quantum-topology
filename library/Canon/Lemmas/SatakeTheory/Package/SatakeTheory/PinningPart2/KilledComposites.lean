import Canon.Lemmas.Homology.ExtInterchange
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses

/-!
# Linear maps that kill composites of an extension

Let `η : F ⟶ F'` be a map of exact functors and `v` an extension of `O` by `M` in integer degrees.
If a linear map kills the composites of `F(v)` with every extension of `F(M)` by `Y`, it kills what
`η` makes of a composite of `F'(v)`. If every extension of `F'(O)` by `Y` is such a composite, it
kills the restrictions of all of them.

The cup product with a class on a closed subset is such a linear map.

## Main results

* `SatakeTheory.apply_eq_zero_of_eq_comp`
* `SatakeTheory.apply_precomp_eq_zero_of_surjective`
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.SatakeTheory

/-- A vector of one factor is the value of a vector of the product. -/
theorem exists_apply_eq {ι : Type*} {V : ι → Type*} [∀ i, Zero (V i)] (i : ι) (v : V i) :
    ∃ h : ∀ i, V i, h i = v := by
  classical
  exact ⟨Pi.single i v, Pi.single_eq_same i v⟩

section General

variable {k : Type*} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {E : Type*} [AddCommGroup E] [Module k E]

/-- A linear map on extensions in an integer degree without extensions is zero. -/
theorem apply_eq_zero_of_forall_subsingleton {A B : C} {r : ℤ} (x : IntExt A B r →ₗ[k] E)
    (h : ∀ s : ℕ, (s : ℤ) = r → Subsingleton (Ext A B s)) (c : IntExt A B r) : x c = 0 := by
  rw [show c = 0 from funext fun s => (h s.1 s.2).elim _ _, map_zero]

variable [EnoughInjectives C] {F F' : C ⥤ C} [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (η : F ⟶ F') {O M Y : C} {p q r : ℤ} (h : p + q = r) (x : IntExt (F.obj O) Y r →ₗ[k] E)
  {v : IntExt O M p}
  (h0 : ∀ b, x (intComp (k := k) (F.obj O) (F.obj M) Y p q r h (intMap (k := k) F O M p v) b) = 0)

include h0 in
/-- A linear map that kills the composites of an extension kills the extensions that a map of exact
functors makes of such composites. -/
theorem apply_eq_zero_of_eq_comp (m : {m : ℕ // (m : ℤ) = p}) {l s : ℕ} (hl : m.1 + l = s)
    (b : Ext (F'.obj M) Y l) (c : IntExt (F.obj O) Y r) (hs : (s : ℤ) = r)
    (hc : c ⟨s, hs⟩ =
      (Ext.mk₀ (η.app O)).comp (((v m).mapExactFunctor F').comp b hl) (zero_add s)) :
    x c = 0 := by
  obtain ⟨p, rfl⟩ := m
  subst hl
  obtain rfl : q = l := by push_cast at hs; omega
  obtain ⟨b', hb'⟩ : ∃ b' : IntExt (F.obj M) Y (l : ℤ),
      b' ⟨l, rfl⟩ = (Ext.mk₀ (η.app M)).comp b (zero_add l) :=
    ⟨fun s => (show l = s.1 by have := s.2; omega) ▸ (Ext.mk₀ (η.app M)).comp b (zero_add l), rfl⟩
  rw [← h0 b']
  congr 1
  funext s
  obtain ⟨s, hs'⟩ := s
  obtain rfl : p + l = s := by push_cast at hs; omega
  have key : ∀ (p' q' : ℕ) (hp' : (p' : ℤ) = p) (hq' : (q' : ℤ) = l) (hpq : p' + q' = p + l),
      c ⟨p + l, hs⟩ = ((v ⟨p', hp'⟩).mapExactFunctor F).comp (b' ⟨q', hq'⟩) hpq := by
    intro p' q' hp' hq' hpq
    obtain rfl : p' = p := by omega
    obtain rfl : q' = l := by omega
    rw [hb', hc, ← Ext.comp_assoc_of_second_deg_zero,
      ExtExternal.mapExactFunctor_naturality η (v ⟨p', hp'⟩)]
    exact (Ext.comp_assoc _ _ _ (zero_add p') hpq (show 0 + p' + q' = p' + q' by omega)).symm
  simp only [intComp, LinearMap.mk₂_apply]
  rw [dif_pos ⟨by omega, by omega⟩]
  exact key _ _ _ _ _

include h0 in
/-- **A linear map that kills the composites of a reaching class kills all restrictions.** -/
theorem apply_precomp_eq_zero_of_surjective (m : {m : ℕ // (m : ℤ) = p})
    (hreach : ∀ q r (hqr : m.1 + q = r), Function.Surjective
      fun b : Ext (F'.obj M) Y q => ((v m).mapExactFunctor F').comp b hqr)
    (hlow : ∀ r < m.1, Subsingleton (Ext (F'.obj O) Y r)) (c : IntExt (F'.obj O) Y r) :
    x (IntExt.precomp (k := k) (η.app O) Y r c) = 0 := by
  rcases lt_or_ge r m.1 with hlt | _
  · exact apply_eq_zero_of_forall_subsingleton (x.comp (IntExt.precomp (k := k) (η.app O) Y r))
      (fun s hs => hlow s (by omega)) c
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((m.1 + l : ℕ) : ℤ) = r := ⟨(r - m.1).toNat, by push_cast; omega⟩
  obtain ⟨b, hb⟩ := hreach l (m.1 + l) rfl (c ⟨m.1 + l, hl⟩)
  exact apply_eq_zero_of_eq_comp η h x h0 m rfl b _ hl
    (congrArg (fun c => (Ext.mk₀ (η.app O)).comp c (zero_add (m.1 + l))) hb.symm)

end General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}

/-- If a cup product is zero, so are its components. -/
theorem closedCupPart_apply_eq_zero {a : ℕ} {x : Paired.closedCohomology X hZ a} {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {h : (pointPushforward X e).obj M}
    (h0 : ((Paired.closedCup x e).app M).hom h = 0) (n : ℕ) :
    Paired.closedCupPart x e n M (h n) = 0 :=
  congrFun h0 n

end SatakePackage.SatakeTheory

end
