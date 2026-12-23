import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.StableHomotopy.FiberLift
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.Roofs

/-!
# Type P on the sphere does not depend on the representative

## Main results

* `SymmetryType.Stabilization.hasTypePOnSphere_iff_of_represents`: whether the partition function of
  a class has Type P on the sphere can be read from any equivariant map that represents the class on
  the universal family of spheres.
* `SymmetryType.Stabilization.hasTypePOnSphere_iff_of_map`: for the class of an equivariant map it
  is read from the map itself.
-/

open CategoryTheory StiefelThom Matrix

namespace Complex.IsTypePTorsor

variable {K K' M M' : Type*} [Group K] [Group K'] [Group M] [Group M'] {d : K →* M} {d' : K' →* M'}
  {θ : M → M} {θ' : M' → M'} {L : Set M} {L' : Set M'}

/-- A torsor with involution that corresponds to one of Type P has Type P. -/
private theorem transport (h : IsTypePTorsor d θ L) (ε : K ≃* K') (φ : M ≃* M')
    (hd : ∀ a, φ (d a) = d' (ε a)) (hθ : ∀ x, φ (θ x) = θ' (φ x)) (hL : ∀ x, φ x ∈ L' ↔ x ∈ L) :
    IsTypePTorsor d' θ' L' := by
  obtain ⟨r, κ, e, hr, hκ, hκr, he, h⟩ := h
  have key : ∀ y ∈ L', φ.symm y ∈ L := fun y hy => (hL _).1 (by rwa [φ.apply_symm_apply])
  refine ⟨r, κ.comp ε.symm.toMonoidHom, e ∘ φ.symm, hr, hκ.comp ε.symm.injective, ?_,
    he.comp ⟨key, φ.symm.injective.injOn, fun x hx => ⟨φ x, (hL x).2 hx, φ.symm_apply_apply x⟩⟩,
    fun y hy => ?_⟩
  · rw [← hκr]
    exact ε.symm.surjective.range_comp κ
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h _ (key y hy)
    have e1 : θ' y = φ (θ (φ.symm y)) := by rw [hθ, φ.apply_symm_apply]
    refine ⟨⟨e1 ▸ (hL _).2 h1, ?_⟩, fun a => ?_⟩
    · rw [e1, Function.comp_apply, φ.symm_apply_apply, h2, Function.comp_apply]
    · have e2 : d' a * y = φ (d (ε.symm a) * φ.symm y) := by
        rw [map_mul, hd, ε.apply_symm_apply, φ.apply_symm_apply]
      rw [e2, Function.comp_apply, φ.symm_apply_apply]
      exact ⟨(hL _).2 (h3 _).1, (h3 _).2⟩

end Complex.IsTypePTorsor

namespace GSpectrum

variable {A A' R Y Y' : GSpectrum.{0} ℤˣ} {m : ℤ}

/-- In a commutative square of equivariant maps with two sides Borel weak equivalences the other two
have values of Type P on corresponding classes. -/
private theorem Hom.HasTypePAt.of_square {p : A ⟶ Y} {p' : A' ⟶ Y'} {a : A ⟶ A'} {b : Y ⟶ Y'}
    (h : p ≫ b = a ≫ p') (ha : borelWeakEquivalences ℤˣ a) (hb : borelWeakEquivalences ℤˣ b)
    (s : A.toSequentialSpectrum.homotopyGroup m) :
    p.HasTypePAt m s ↔ p'.HasTypePAt m (SequentialSpectrum.Hom.homotopyGroupMap a.hom m s) := by
  have h' : p.hom ≫ b.hom = a.hom ≫ p'.hom := congrArg Hom.hom h
  let ε := MulEquiv.ofBijective _ ((SequentialSpectrum.weakEquivalences_loopMap_iff b.hom).2 hb m)
  let φ := MulEquiv.ofBijective _
    (SequentialSpectrum.weakEquivalences_fiberMap a.hom b.hom h' ha hb m)
  have comp : ∀ {X₁ X₂ X₃ X₄ : SequentialSpectrum.{0}} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₄} {f' : X₁ ⟶ X₃}
      {g' : X₃ ⟶ X₄} (_ : f ≫ g = f' ≫ g') (x : X₁.homotopyGroup m),
      SequentialSpectrum.Hom.homotopyGroupMap g m (SequentialSpectrum.Hom.homotopyGroupMap f m x) =
        SequentialSpectrum.Hom.homotopyGroupMap g' m
          (SequentialSpectrum.Hom.homotopyGroupMap f' m x) := fun {_ _ _ _ f g f' g'} e x => by
    rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, e,
      SequentialSpectrum.Hom.homotopyGroupMap_comp]
  have hd : ∀ x,
      φ (SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p.hom) m x) =
        SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberIncl p'.hom) m (ε x) :=
    comp (SequentialSpectrum.fiberIncl_fiberMap a.hom b.hom h')
  have hθ : ∀ x, φ (SequentialSpectrum.Hom.homotopyGroupMap (p.fiberAct (-1)) m x) =
      SequentialSpectrum.Hom.homotopyGroupMap (p'.fiberAct (-1)) m (φ x) :=
    comp (SequentialSpectrum.hom_ext fun n q => ContinuousMap.MappingFiber.ext
      (a.hom_act n (-1) q.1.1) fun r => b.hom_act n (-1) (q.1.2 r))
  have hL : ∀ x, SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p'.hom) m
      (φ x) = SequentialSpectrum.Hom.homotopyGroupMap a.hom m s ↔
        SequentialSpectrum.Hom.homotopyGroupMap (SequentialSpectrum.fiberProj p.hom) m x = s :=
    fun x => (Eq.congr_left (SequentialSpectrum.homotopyGroupMap_fiberProj_fiberMap m a.hom b.hom h'
      x)).trans (ha m).1.eq_iff
  refine ⟨fun hP => hP.transport ε φ hd hθ hL, fun hP => hP.transport ε.symm φ.symm (fun x => ?_)
    (fun x => ?_) fun x => ?_⟩
  · rw [φ.symm_apply_eq, hd, ε.apply_symm_apply]
  · rw [φ.symm_apply_eq, hθ, φ.apply_symm_apply]
  · exact (hL _).symm.trans (by rw [φ.apply_symm_apply]; rfl)

/-- A map into the target of a weak equivalence keeps values of Type P. -/
private theorem Hom.HasTypePAt.comp_iff (p : A ⟶ Y) {v : Y ⟶ Y'} (hv : borelWeakEquivalences ℤˣ v)
    (s : A.toSequentialSpectrum.homotopyGroup m) : (p ≫ v).HasTypePAt m s ↔ p.HasTypePAt m s := by
  have h := of_square (p := p) (p' := p ≫ v) (a := 𝟙 A) (Category.id_comp _).symm
    ((borelWeakEquivalences ℤˣ).id_mem A) hv s
  rwa [id_hom, SequentialSpectrum.Hom.homotopyGroupMap_id, Iff.comm] at h

/-- The value on a class does not depend on the map that represents a morphism of the homotopy
category. -/
private theorem Hom.HasTypePAt.of_represents {ρ : Roof R Y} {w : A ⟶ R} {p : A ⟶ Y'} {v : Y ⟶ Y'}
    (hw : borelWeakEquivalences ℤˣ w) (hv : borelWeakEquivalences ℤˣ v)
    (hp : (toBorelHomotopyCategory ℤˣ).map p =
      (toBorelHomotopyCategory ℤˣ).map w ≫ ρ.toHom ≫ (toBorelHomotopyCategory ℤˣ).map v)
    {s : A.toSequentialSpectrum.homotopyGroup m} {t : ρ.apex.toSequentialSpectrum.homotopyGroup m}
    (hst : SequentialSpectrum.Hom.homotopyGroupMap w.hom m s =
      SequentialSpectrum.Hom.homotopyGroupMap ρ.back.hom m t) :
    p.HasTypePAt m s ↔ ρ.fwd.HasTypePAt m t := by
  let P (ζ : Roof R Y') : Prop := ∃ x, SequentialSpectrum.Hom.homotopyGroupMap ζ.back.hom m x =
    SequentialSpectrum.Hom.homotopyGroupMap w.hom m s ∧ ζ.fwd.HasTypePAt m x
  have hP : ∀ ζ ξ, Roof.Step ζ ξ → (P ζ ↔ P ξ) := by
    rintro _ _ (⟨u, hu, q, t, ht⟩ | ⟨u, hu, H⟩)
    · have h : ∀ y, (t ≫ q).HasTypePAt m y ↔
          q.HasTypePAt m (SequentialSpectrum.Hom.homotopyGroupMap t.hom m y) :=
        of_square (Category.comp_id _) ht ((borelWeakEquivalences ℤˣ).id_mem Y')
      refine (ht m).2.exists.trans (exists_congr fun y => and_congr (Eq.congr_left ?_) (h y).symm)
      exact (SequentialSpectrum.Hom.homotopyGroupMap_comp t.hom u.hom m y).symm
    · exact exists_congr fun x => and_congr_right fun _ =>
        (comp_iff H (borelWeakEquivalences_pathEval Y' 0) x).trans
          (comp_iff H (borelWeakEquivalences_pathEval Y' 1) x).symm
  have h1 : P ⟨A, w, hw, p⟩ ↔ p.HasTypePAt m s :=
    ⟨fun ⟨x, hx, h⟩ => (hw m).1 hx ▸ h, fun h => ⟨s, rfl, h⟩⟩
  have h2 : P (ρ.comp v) ↔ (ρ.fwd ≫ v).HasTypePAt m t :=
    ⟨fun ⟨x, hx, h⟩ => (ρ.back_mem m).1 (hx.trans hst) ▸ h, fun h => ⟨t, hst.symm, h⟩⟩
  have h3 : (ρ.comp v).toHom = ρ.toHom ≫ (toBorelHomotopyCategory ℤˣ).map v :=
    ((ρ.comp v).toHom_eq_iff _).2 <| by
      rw [← Category.assoc]
      exact (Functor.map_comp _ _ _).trans (congrArg (· ≫ _) ρ.map_back_comp_toHom.symm)
  rw [← h1, ← comp_iff ρ.fwd hv, ← h2]
  exact Roof.iff_of_toHom_eq hP ((Roof.toHom_eq_iff _ _).2 (h3 ▸ hp))

end GSpectrum

namespace SymmetryType.Stabilization

open GSpectrum

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ) {Y : GSpectrum.{0} ℤˣ}

/-- **Type P on the sphere can be read from every representative.**  Let the equivariant map `p`
represent the composite of the collapse map of the universal family of spheres with the class `F`,
up to the Borel weak equivalences `w` and `v`, and let `w` take the class `s` to the class of the
fibre sphere.  Then the partition function of `F` on the sphere has Type P exactly when the torsor
with involution that `p` assigns to `s` has Type P. -/
theorem hasTypePOnSphere_iff_of_represents {A' Y' : GSpectrum.{0} ℤˣ}
    {F : BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k) Y}
    {w : A' ⟶ reflectionSpectrum (sign (T.extendedRep (k + 1)))
      (rotation (T.extendedRep (k + 1))) (MonoidHom.id (T.extendedGroup (k + 1))) false (n + k)}
    {p : A' ⟶ Y'} {v : Y ⟶ Y'} (hw : borelWeakEquivalences ℤˣ w) (hv : borelWeakEquivalences ℤˣ v)
    (hp : (toBorelHomotopyCategory ℤˣ).map p = (toBorelHomotopyCategory ℤˣ).map w ≫
      (toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F ≫
        (toBorelHomotopyCategory ℤˣ).map v)
    {s : A'.toSequentialSpectrum.homotopyGroup (n + k : ℕ)}
    (hs : SequentialSpectrum.Hom.homotopyGroupMap w.hom (n + k : ℕ) s = T.sphereClass k) :
    T.HasTypePOnSphere k F ↔ p.HasTypePAt (n + k : ℕ) s := by
  refine ⟨?_, fun h => ⟨A', Y', w, p, v, s, hw, hv, hp, hs, h⟩⟩
  rintro ⟨A₁, Y₁, w₁, p₁, v₁, s₁, hw₁, hv₁, hp₁, hs₁, h⟩
  obtain ⟨ρ, hρ⟩ := Roof.exists_toHom_eq
    ((toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F)
  obtain ⟨t, ht⟩ := (ρ.back_mem (n + k : ℕ)).2 (T.sphereClass k)
  have e {Z : GSpectrum.{0} ℤˣ} (q : Y ⟶ Z) : (toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫
      F ≫ (toBorelHomotopyCategory ℤˣ).map q = ρ.toHom ≫ (toBorelHomotopyCategory ℤˣ).map q := by
    rw [hρ, Category.assoc]
  rw [e] at hp hp₁
  exact (Hom.HasTypePAt.of_represents hw hv hp (hs.trans ht.symm)).2
    ((Hom.HasTypePAt.of_represents hw₁ hv₁ hp₁ (hs₁.trans ht.symm)).1 h)

/-- The partition function of the class of an equivariant map `f` on the sphere has Type P exactly
when the torsor with involution that `f` assigns to the fibre sphere of the universal family of
spheres has Type P. -/
theorem hasTypePOnSphere_iff_of_map (f : T.equivariantMadsenTillmannSuspension k ⟶ Y) :
    T.HasTypePOnSphere k ((toBorelHomotopyCategory ℤˣ).map f) ↔
      (T.sphereFamily k ≫ f).HasTypePAt (n + k : ℕ) (T.sphereClass k) :=
  T.hasTypePOnSphere_iff_of_represents k ((borelWeakEquivalences ℤˣ).id_mem _)
    ((borelWeakEquivalences ℤˣ).id_mem _) (by simp)
    (SequentialSpectrum.Hom.homotopyGroupMap_id _ _)

end SymmetryType.Stabilization
