/-
The value of a map that counts triangles at the homogeneous generator of a wound class.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.RefinedNotions.OpenBookClass.GeneratorModel
import Canon.Lemmas.RefinedNotions.OpenBookClass.HatEntries
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensClass
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundImage

/-!
# The value at the homogeneous generator of a wound class

The lower circles and the wound family of a frame have a class of generators whose plus homology
over the integers is infinite cyclic, for coefficients that count discs.  The homology of its hat
complex at the basepoint before the first turn of the returning longitude is trivial.  Then a map
that counts triangles sends the homogeneous class over a generator of the plus homology to the class
of the least generator of the cores, up to sign.

## Main result

* `RefinedNotions.OpenBookClass.exists_isGeneratorClass_of_counts`: the value.
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis Finsupp
open FloerAnalysis.Degeneration FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.DiscLevels (weightCount)
open FurtherProofs.OpenBook FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {i₀ : Fin d} {A₀ : C(S, Circle)} {c : Fin d → Circle}

/-- **The value at the homogeneous generator**, for coefficients that count discs. -/
theorem exists_isGeneratorClass_of_counts (hn : 3 ≤ n) (hdn : d < n) (hfar : F.HasFarData)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) (hA₀ : IsFrameAngle F i₀ A₀)
    (hc : IsLeastTuple F A₀ c)
    (hH : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.wound (bumpShift n)))
      {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0) {s : ℤ}
    (hs : 3 ≤ s) (hs' : Even s)
    (hθ : IsTorsionGenerator (range ∘ F.wound (bumpShift n)) (range ∘ F.core) (F.bumpPoint n 1)
      ⟨_, F.woundTheta_mem (bumpShift n)⟩)
    -- the degrees of the generators of the cores
    {M : SymmetricProductSpace S d → ℤ} (hM : ∀ (v v' : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v v') (μ m : ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) (F.bumpPoint n 1) φ m →
          M v - M v' = μ - 2 * m)
    -- the class of the first generator
    {G : Set (Gen F.lower (F.wound (bumpShift n)))} {p₀ : Gen F.lower (F.wound (bumpShift n))}
    (hp₀ : p₀.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hp₀G : p₀ ∈ G) (hG : ∀ x, x ∈ G ↔ Nonempty (Cls F.lower (F.wound (bumpShift n)) p₀ x))
    (hloop : ∀ x ∈ G,
      HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n 1) F.μ (-s) x.1)
    -- the discs
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {w : ∀ x y, Disc F.lower (F.wound (bumpShift n)) J x y → ℤ} (hw : ∀ x y t, IsUnit (w x y t))
    (hdisc : AreDiscClasses fun x y (t : Disc F.lower (F.wound (bumpShift n)) J x y) => t.1.1)
    (hone : ∀ q₀ : Gen F.lower (F.wound (bumpShift n)), (q₀.1 = SymmetricProductSpace.mk fun j =>
        F.wound (bumpShift n) j (F.returnTuple n c 0 j)) →
      (⋃ (ψ : Cls F.lower (F.wound (bumpShift n)) p₀ q₀)
        (_ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ
          (lensMultiplicity F n (F.s₀ - 2 * Real.pi * F.turnsAt (c F.μ) 0))),
          Orbits F.lower (F.wound (bumpShift n)) J ψ).ncard = 1)
    -- the complexes
    {κ κ₀ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower (F.wound (bumpShift n)) → ℤ → ℤ}
    {κ' : Gen F.lower F.core → Gen F.lower F.core → ℤ → ℤ}
    (hκ : ∀ x y, κ x y 0 = weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 1) x y 0)
    (hκ₀ : ∀ x y, κ₀ x y 0 = weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 0) x y 0)
    (hcls : ∀ x y k, κ x y k ≠ 0 → ∃ φ : Cls F.lower (F.wound (bumpShift n)) x y,
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ 1 ∧
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (F.bumpPoint n 1) φ k)
    (hneg : ∀ x y k, k < 0 → κ x y k = 0)
    (hsq : levelDifferential (fun x y : G => κ x.1 y.1) Flavour.plus.levels ∘ₗ
      levelDifferential (fun x y : G => κ x.1 y.1) Flavour.plus.levels = 0)
    (e : levelHomology (fun x y : G => κ x.1 y.1) Flavour.plus.levels ≃+ ℤ)
    (hsq₀ : ∀ v, levelDifferential (fun x y : G => κ₀ x.1 y.1) Flavour.hat.levels
      (levelDifferential (fun x y : G => κ₀ x.1 y.1) Flavour.hat.levels v) = 0)
    (hex : ∀ v, levelDifferential (fun x y : G => κ₀ x.1 y.1) Flavour.hat.levels v = 0 →
      ∃ b, levelDifferential (fun x y : G => κ₀ x.1 y.1) Flavour.hat.levels b = v)
    (hcls' : ∀ x y, κ' x y 0 ≠ 0 → ∃ φ : Cls F.lower F.core x y,
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ 1 ∧
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) (F.bumpPoint n 1) φ 0)
    {v₀ : (univ : Set (Gen F.lower F.core))}
    (hv₀ : v₀.1.1 = SymmetricProductSpace.mk fun j => F.core j (c j))
    (hlow : levelDifferential (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
        Flavour.hat.levels (single (v₀, ⟨0, rfl⟩) 1) = 0 →
      (∀ b, levelDifferential (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
        Flavour.hat.levels b ≠ single (v₀, ⟨0, rfl⟩) 1) →
      ∀ (v : ↥(univ : Set (Gen F.lower F.core)) × Flavour.hat.levels →₀ ℤ) (e : ℤ),
        e < M v₀.1.1 → e ≡ M v₀.1.1 [ZMOD s] →
        levelDifferential (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
          Flavour.hat.levels v = 0 →
        (∀ y, v y ≠ 0 → M y.1.1.1 = e ∧ Nonempty (Cls F.lower F.core v₀.1 y.1.1)) →
        ∃ b, levelDifferential (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
          Flavour.hat.levels b = v)
    -- the map
    {φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → ℤ} (hφ : IsTriangleCount F n φ)
    (hcomm : ∀ v, levelMap (fun (x : (univ : Set (Gen F.lower (F.wound (bumpShift n)))))
        (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) => φ x.1 y.1) Flavour.hat.levels
          (levelDifferential (fun x y : (univ : Set (Gen F.lower (F.wound (bumpShift n)))) =>
            κ x.1 y.1) Flavour.hat.levels v) =
      levelDifferential (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
        Flavour.hat.levels (levelMap (fun (x : (univ : Set (Gen F.lower (F.wound (bumpShift n)))))
          (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) => φ x.1 y.1) Flavour.hat.levels v))
    {m : levelHomology (fun x y : G => κ x.1 y.1) Flavour.hat.levels →ₗ[ℤ[X]]
      levelHomology (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1) Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap (fun (x : G) (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) =>
      φ x.1 y.1) Flavour.hat.levels) m)
    {r : G → G → Prop} (hr : ∀ x y, r x y → ∃ (ψ : Cls F.lower (F.wound (bumpShift n)) x.1 y.1)
      (k : ℤ), IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
        (F.bumpPoint n 1) ψ k ∧
          IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ (2 * k))
    {a : levelHomology (fun x y : G => κ x.1 y.1) Flavour.hat.levels}
    (ha : AnalyticDiagram.IsHomogeneousGenerator.model (fun x y : G => κ x.1 y.1) r a) :
    ∃ b, IsGeneratorClass v₀ b ∧ (m a = b ∨ m a = -b) := by
  have hn0 : 0 < n := by omega
  have haux (a b : ℤ) (h : a - b = 1 - 2 * 0) : b = a - 1 := by omega
  have hw1 := F.bumpPoint_notMem (n := n) (j := 1) (by omega)
  have : Finite (Gen F.lower (F.wound (bumpShift n))) :=
    ((F.bumpTriple n hw1).pair 0 1 (by decide)).finite_generator
  have : Finite (Gen F.lower F.core) :=
    ((F.bumpTriple n hw1).pair 0 2 (by decide)).finite_generator
  have : Finite Flavour.hat.levels := (finite_singleton (0 : ℤ)).to_subtype
  have hlev : Subsingleton Flavour.hat.levels := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  -- the lens
  have hq : IsCrossingTuple (range ∘ F.lower) (F.wound (bumpShift n)) (F.returnTuple n c 0) :=
    F.isCrossingTuple_wound_iff.2 (.inl ⟨c, 0, hc.isCrossingTuple, hn0, .inr rfl⟩)
  let q₀ : Gen F.lower (F.wound (bumpShift n)) :=
    ⟨SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n c 0 j),
      mk_mem_torus_iff.2 hq, fun j => F.wound (bumpShift n) j (F.returnTuple n c 0 j),
        fun j => mem_range_self _, rfl⟩
  obtain ⟨φ₀, hℓ, hμ₀, -⟩ := exists_isDomain_lens (D := (F.bumpTriple n hw1).pair 0 1 (by decide))
    (F := F) (n := n) rfl rfl
    hc.isCrossingTuple (k := 0) hn0 (x := p₀) (y := q₀) hp₀ rfl
  -- the generators and their degrees
  let i : G × Flavour.hat.levels →
      ↥(univ : Set (Gen F.lower (F.wound (bumpShift n)))) × Flavour.hat.levels :=
    Prod.map (inclusion (subset_univ _)) id
  have hi : Injective i := (inclusion_injective _).prodMap injective_id
  have hbij {P : Type} : Bijective fun z : ↥(univ : Set P) × Flavour.hat.levels => z.1.1 :=
    ⟨fun z z' h => Prod.ext (Subtype.ext h) (Subsingleton.elim _ _),
      fun x => ⟨(⟨x, trivial⟩, ⟨0, rfl⟩), rfl⟩⟩
  obtain ⟨σ, κ₁, b, deg, hT, hdeg, hdegM⟩ := exists_woundDegrees
    (π := fun x : G × Flavour.hat.levels => x.1.1) hn hdn hA₀ hc hH hP hne hθ hM
    hp₀ (hbij.injective.comp hi) (fun x => (hG _).1 x.1.2) fun x => hloop _ x.1.2
  obtain ⟨deg, rfl⟩ : ∃ f : G → ℤ, deg = fun x => f x.1 := ⟨fun x => deg (x, ⟨0, rfl⟩),
    funext fun x => congrArg deg (Prod.ext rfl (Subsingleton.elim _ _))⟩
  let p : G × Flavour.hat.levels := (⟨p₀, hp₀G⟩, ⟨0, rfl⟩)
  let q : G × Flavour.hat.levels := (⟨q₀, (hG _).2 ⟨φ₀⟩⟩, ⟨0, rfl⟩)
  let A' := levelDifferential (fun x y : (univ : Set (Gen F.lower (F.wound (bumpShift n)))) =>
    κ x.1 y.1) Flavour.hat.levels
  let A := levelDifferential (fun x y : G => κ x.1 y.1) Flavour.hat.levels
  let B := levelDifferential (fun x y : G => κ₀ x.1 y.1) Flavour.hat.levels
  let D := levelDifferential (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
    Flavour.hat.levels
  let Φ := levelMap (fun (x : (univ : Set (Gen F.lower (F.wound (bumpShift n)))))
    (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) => φ x.1 y.1) Flavour.hat.levels
  have h1 (z z') : A' (single z 1) z' =
      weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 1) z.1.1 z'.1.1 0 :=
    (levelDifferential_hat_single (fun x y : (univ : Set (Gen F.lower (F.wound (bumpShift n)))) =>
      κ x.1 y.1) z z').trans (hκ _ _)
  have h2 (x x') : A (single x 1) x' = A' (single (i x) 1) (i x') :=
    (levelDifferential_hat_single (fun x y : G => κ x.1 y.1) x x').trans
      (levelDifferential_hat_single (fun x y : (univ : Set (Gen F.lower (F.wound (bumpShift n)))) =>
        κ x.1 y.1) (i x) (i x')).symm
  have h3 (x x') : B (single x 1) x' =
      weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 0) x.1.1 x'.1.1 0 :=
    (levelDifferential_hat_single (fun x y : G => κ₀ x.1 y.1) x x').trans (hκ₀ _ _)
  have h4 : ∀ v, A (A v) = 0 := levelDifferential_hat_eq_zero (fun _ _ _ => hneg _ _ _) hsq
  have h5 (z y) : Φ (single z 1) y = φ z.1.1 y.1.1 :=
    levelMap_hat_single (fun (x : (univ : Set (Gen F.lower (F.wound (bumpShift n)))))
      (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) => φ x.1 y.1) z y
  have h7 : ∀ y y', D (single y 1) y' ≠ 0 → M y'.1.1.1 = M y.1.1.1 - 1 := fun y y' h => by
    obtain ⟨ψ, hψ, hψ'⟩ := hcls' _ _ ((levelDifferential_hat_single
      (fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1) y y').symm.trans_ne h)
    exact haux _ _ (hM _ _ ψ _ _ hψ hψ')
  have h8 : ∀ z, z ∈ range i ↔ Nonempty (Cls F.lower (F.wound (bumpShift n)) p₀ z.1.1) :=
    fun z => ⟨by
      rintro ⟨x, rfl⟩
      exact (hG _).1 x.1.2, fun h => ⟨(⟨z.1.1, (hG _).2 h⟩, z.2), rfl⟩⟩
  obtain ⟨hst, h0, η, himg⟩ := hT.exists_image (R := ℤ) (J := J) (w := w)
    (ζ := fun z : ↥(univ : Set (Gen F.lower (F.wound (bumpShift n)))) × Flavour.hat.levels => z.1.1)
    (ρ := fun y : ↥(univ : Set (Gen F.lower F.core)) × Flavour.hat.levels => y.1.1) (i := i)
    (A' := A') (Φ := Φ) (D := D) (A := A) (B := B) (φ := φ) (M := M) (v₀ := (v₀, ⟨0, rfl⟩)) (p := p)
    (q := q) hn hdn hfar hadm hA₀ hc hH hP hne hs hs' hdeg hdegM hp₀ rfl hμ₀ hℓ (hone q₀ rfl) hdisc
    hw hbij hbij hi h8 h1 h2 h3 h4 hsq₀ hex hφ h5 hcomm h7 hv₀ hlow
  -- the value
  have h9 (x) (hx : A x = 0) (hx' : IsLed (fun x => deg x.1) s p x) :
      ∃ b, levelMap (fun (x : G) (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) => φ x.1 y.1)
        Flavour.hat.levels x = single (v₀, ⟨0, rfl⟩) (η : ℤ) + D b := by
    obtain ⟨b, hb⟩ := himg x hx hx'
    refine ⟨b, Eq.trans ?_ hb⟩
    exact (LinearMap.congr_fun (levelMap_comp_mapDomain
      (fun (x : (univ : Set (Gen F.lower (F.wound (bumpShift n)))))
        (y : (univ : Set (Gen F.lower F.core))) (_ : ℤ) => φ x.1 y.1)
          (inclusion (subset_univ _)) _) x).symm
  have h10 (x y : G) (k : ℤ) (h : κ x.1 y.1 k ≠ 0) : deg y ≡ deg x + 2 * k - 1 [ZMOD s] := by
    obtain ⟨ψ, hψ, hψ'⟩ := hcls _ _ _ h
    convert hdeg.modEq (x := (x, ⟨0, rfl⟩)) (x' := (y, ⟨0, rfl⟩)) hn hψ hψ' using 1
    ring
  have h11 (x y : G) (h : r x y) : deg y ≡ deg x [ZMOD s] := by
    obtain ⟨ψ, k, hk, hμ⟩ := hr x y h
    convert hdeg.modEq (x := (x, ⟨0, rfl⟩)) (x' := (y, ⟨0, rfl⟩)) hn hμ hk using 1
    ring
  exact hst.exists_isGeneratorClass (κ := fun x y : G => κ x.1 y.1) (deg := deg)
    (κ' := fun x y : (univ : Set (Gen F.lower F.core)) => κ' x.1 y.1)
    (f := fun x y _ => φ x.1 y.1) (y := v₀) (η := η) hs h9 (fun _ _ _ => hneg _ _ _)
    hsq h10 e h11 ha hm h0

end RefinedNotions.OpenBookClass

end
