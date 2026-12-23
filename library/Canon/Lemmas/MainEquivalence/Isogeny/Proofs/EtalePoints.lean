import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineInfinity
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.MainEquivalence.AffineMaps.Proofs.EtaleCancellation
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Existence.Proofs.DecidedPoints
import Canon.Lemmas.Unicity.Density

/-!
# Étale points detect sheaves

Let `F` be an Artin stack, locally almost of finite type over an algebraically closed field `k`.  If
each point of `F` over `k` is equivalent to one of a family of étale points, then all primes of a
smooth chart are seen from the members of the family.  So a sheaf on `F` is zero as soon as its
inverse images to these points are.

## Main results

* `SatakeTheory.MainEquivalence.exists_flat_edge_of_points`: the primes.
* `SatakeTheory.MainEquivalence.isZero_of_etalePoints`: sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet DerivedGeometry Simplicial Opposite DerivedGeometry.Prestack
  InfinityCat

namespace SatakeTheory.MainEquivalence

/-- A flat map sees all primes beneath those it sees. -/
theorem mem_range_comap_of_le {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.Flat)
    {p : PrimeSpectrum A} {q : PrimeSpectrum B} (h : p ≤ PrimeSpectrum.comap f q) :
    p ∈ Set.range (PrimeSpectrum.comap f) := by
  obtain ⟨r, -, hr⟩ := hf.generalizingMap_comap ((PrimeSpectrum.le_iff_specializes _ _).1 h)
  exact ⟨r, hr⟩

/-- Primes in the kernel of one way around a square lie below those of the other way. -/
theorem le_comap_comap {k : Type u} [CommRing k] {A B B' C K : CommAlgCat.{u} k} {g : A ⟶ B'}
    {d : B' ⟶ C} {e : A ⟶ B} {m : B ⟶ C} (h : g ≫ d = e ≫ m) {i : B' ≅ K} {φ : A ⟶ K}
    (hφ : g ≫ i.hom = φ) {p : PrimeSpectrum A} (hp : p.asIdeal ≤ RingHom.ker φ.hom)
    (q : PrimeSpectrum C) : p ≤ PrimeSpectrum.comap e.hom.toRingHom
      (PrimeSpectrum.comap m.hom.toRingHom q) := fun x hx => by
  have h₁ : g.hom x = 0 := by
    rw [← Category.comp_id g, ← i.hom_inv_id, reassoc_of% hφ]
    exact (congrArg i.inv.hom (RingHom.mem_ker.1 (hp hx))).trans (map_zero _)
  have h₂ : m.hom (e.hom x) = 0 :=
    congr(CommAlgCat.Hom.hom $h x).symm.trans ((congrArg d.hom h₁).trans (map_zero _))
  exact (congrArg (· ∈ q.asIdeal) h₂).mpr q.asIdeal.zero_mem

variable {k : Type u} [Field k] [IsAlgClosed k] {F : Prestack k}

/-- **All primes are seen from étale points**, if these are all the points over `k`. -/
theorem exists_flat_edge_of_points {ι : Type*} {t : ι → (point k ⟶ F)}
    (ht : ∀ j, IsAffineMorphismWith F.proj
      {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
        animatedAlgebras.IsEtale e} (Hom.points (t j)))
    (h : ∀ y : point k ⟶ F, ∃ j, AreNaturallyEquivalentOver F.proj y.hom.left (t j).hom.left)
    {u : F.points _⦋0⦌} (hu : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) F.proj u))
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) F.proj u)) :
    ∃ (j : ι) (x : (point k).points _⦋0⦌) (z : F.points _⦋0⦌)
      (_ : (Hom.points (t j)).app _ x = z) (e : Edge u z),
      animatedAlgebras.IsFlat (F.proj.app _ e.edge) ∧ p ∈ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) F.proj e).hom.toRingHom) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations F.property
  have := quasicategory_of_leftFibrations (point k).property
  obtain ⟨T, τ, s, hτ, hs, rfl⟩ : ∃ (T : SSet.{u + 1}) (τ : T ⟶ F.points) (s : T _⦋0⦌),
      leftFibrations τ ∧ IsStronglyInitial s ∧ τ.app _ s = u :=
    ⟨_, altSlice.forget (SSet.const u : Δ[0] ⟶ F.points), sliceIdentity u,
      altSlice.leftFibrations_forget _, HomInitial.isStronglyInitial_identity u,
      SSet.yonedaEquiv_const u⟩
  have hq : leftFibrations (τ ≫ F.proj) :=
    MorphismProperty.comp_mem (W := leftHornInclusions.rlp) _ _ hτ F.property
  -- a closed point in the closure
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  obtain ⟨s₁, h₁, g₁, hg₁⟩ := exists_edge_discretePoint hq s (R := .of k k) (CommAlgCat.ofHom φ)
  let a := discreteVertex (CommAlgCat.of k k)
  have ha : IsStronglyInitial a :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
      (isStronglyInitial_ofAlgebraFunctor_ground k)
  obtain ⟨y, hy⟩ := LanglandsTheory.exists_section_point F ha (τ.app _ s₁) h₁
  obtain ⟨j, hj⟩ := h y
  obtain ⟨d, -⟩ := hj.areNaturallyEquivalent.exists_edge a
  obtain ⟨s₂, d₁, h₂, -⟩ := hτ.exists_edge_lift s₁ (d.ofEq hy rfl)
  -- the étale map
  obtain ⟨v, e, hv, he⟩ := IsAffineMorphismWith.exists_edge_pullback
    (S := {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
      animatedAlgebras.IsEtale e}) (fun t => isEtale_δ_one_of_isNoetherianRing t)
    (fun e he _ => animatedAlgebras.isEtale_of_isInvertibleEdge e he) F.property (ht j) hτ hs
  obtain ⟨v', hv₁, hv₂⟩ := exists_pullback_vertex τ (Hom.points (t j)) s₂ a h₂
  obtain ⟨μ⟩ := hv.nonempty_edge v'
  let μ₁ : Edge ((pullback.fst τ (Hom.points (t j))).app _ v) s₂ :=
    (μ.map (pullback.fst τ (Hom.points (t j)))).ofEq rfl hv₁
  obtain ⟨c⟩ := hs.nonempty_edge s₂
  obtain ⟨α⟩ := hs.nonempty_compStruct g₁ d₁ c
  obtain ⟨β⟩ := hs.nonempty_compStruct e μ₁ c
  let π := animatedAlgebras.piZero k
  have key : pointMap π (τ ≫ F.proj) g₁ ≫ pointMap π (τ ≫ F.proj) d₁ =
      pointMap π (τ ≫ F.proj) e ≫ pointMap π (τ ≫ F.proj) μ₁ :=
    (AffineOpenPoints.pointMap_comp _ _ α).trans (AffineOpenPoints.pointMap_comp _ _ β).symm
  have h₃ : (τ ≫ F.proj).app _ s₂ = a :=
    (congrArg (F.proj.app _) h₂).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (t j)) (op ⦋0⦌)) a)
  let κ := DiscretePoint.ringIso ⟨s₂, .of k k, h₃⟩
  let q : PrimeSpectrum (pointRing π (τ ≫ F.proj) s₂) :=
    PrimeSpectrum.comap κ.hom.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  have hn : IsNoetherianRing (pointRing π F.proj (τ.app _ s)) :=
    Algebra.FiniteType.isNoetherianRing k _
  have hflat : animatedAlgebras.IsFlat (F.proj.app _ (e.map τ).edge) := (he
    ((isNoetherianRing_piZeroChain_source ((e.map τ).map F.proj)).2 hn)).1
  refine ⟨j, (pullback.snd τ (Hom.points (t j))).app _ v,
    τ.app _ ((pullback.fst τ (Hom.points (t j))).app _ v), ?_, e.map τ, hflat,
    mem_range_comap_of_le (q := PrimeSpectrum.comap
      (pointMap π (τ ≫ F.proj) μ₁).hom.toRingHom q) ?_ ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := τ) (g := Hom.points (t j))).symm (op ⦋0⦌)) v
  · exact (animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.Flat)
      RingHom.Flat.respectsIso ((e.map τ).map F.proj)).2 hflat.1
  · exact le_comap_comap key hg₁ (hpm.trans hφ.ge) q

/-- **Étale points detect sheaves**, if these are all the points over `k`. -/
theorem isZero_of_etalePoints [CharZero k] (hF : IsArtinStack F)
    (hl : IsLocallyAlmostOfFiniteType F) {ι : Type*} {t : ι → (point k ⟶ F)}
    (ht : ∀ j, IsAffineMorphismWith F.proj
      {e | IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
        animatedAlgebras.IsEtale e} (Hom.points (t j)))
    (h : ∀ y : point k ⟶ F, ∃ j, AreNaturallyEquivalentOver F.proj y.hom.left (t j).hom.left)
    {V : StableHomotopy (isStableCategory_qcoh F)} (hV : ∀ j, IsZero ((inverseImage (t j)).obj V)) :
    IsZero V := by
  have := quasicategory_dgAlgebra k
  have hT := AnimatedEquivalence.isEquivalence_toAnimated k
  have := pointSlice.quasicategory_base F
  obtain ⟨G, rfl⟩ : ∃ G : (QCoh F : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj G : hoFunctor.obj (QCoh F : SSet.{u + 1})) = V :=
    Truncated.HomotopyCategory.mk_surjective V
  obtain ⟨-, -, κ, -, v, hv⟩ := hF
  choose w b hb using fun i => exists_dgPoint_model hT (v i)
  choose a ha using fun i => exists_inverse_edge (hb i)
  have hw (i) : ∀ n a, ((valueTuple F G (w i)).obj a).toDGModule.HomologyVanishes n := fun n => by
    refine homologyVanishes_of_seen G (w i) fun p => ?_
    have hs := IsSmoothPoint.of_isInvertibleEdge (Y := F) (hv.1 i) (b i) (hb i)
    obtain ⟨l, x, z, rfl, e, he, hp⟩ := exists_flat_edge_of_points ht h
      (finiteType_pointRing_of_isSmoothPoint (hl.2 0) hs) p
    obtain ⟨x', c, hc⟩ := exists_dgPoint_model hT x
    obtain ⟨ε, ⟨s⟩⟩ := (isEquivalence_dgPoints_fst hT F).exists_edge_lift
      (x' := (dgPointsMap (t l)).app _ x') e (c.map (Hom.points (t l)))
    refine ⟨(dgPointsMap (t l)).app _ x', ε, ?_, range_comap_pointMap_subset _ _ s (hc.map _) hp,
      LanglandsTheory.forall_homologyVanishes_of_isZero_sheafPullback (t l) G (hV l) x' n⟩
    have hf := animatedAlgebras.IsFlat.comp (s.map F.proj) he
      (animatedAlgebras.isEtale_of_isInvertibleEdge _ ((hc.map (Hom.points (t l))).map F.proj)).1
    exact hf
  refine (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _)
    (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange _).2.2 G).2 fun y n => homologyVanishes_of_seen G y fun p => ?_
  obtain ⟨i, z, e, e', he, -, hp⟩ := exists_dgPoints_edges_of_isSmoothAtlas hT hv a
    (fun i => (ha i).1) y p
  exact ⟨z, e, he.1, hp, homologyVanishes_valueTuple_of_edge G e' (hw i) n⟩

end SatakeTheory.MainEquivalence

end
