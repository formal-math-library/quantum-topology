import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPowers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetTower
import Mathlib.Data.Fintype.EquivFin

/-!
# Jets of changes of frames of several bundles

A chain of bundles at one point has one coordinate and a frame over the disc for each bundle.  The
jets of their changes are the families of jets of changes of coordinate and arcs, of an order for
each bundle, with one common change of the coordinate.

## Main definitions and results

* `SatakeTheory.OneLabel.chainJet`, `SatakeTheory.OneLabel.chainJets`: the groups.
* `SatakeTheory.OneLabel.exists_universalChainJet`: they are the values of a universal one over a
  smooth domain.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry TensorProduct

namespace SatakeTheory.OneLabel

section Group

variable (k H R S : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] {I J : Type} (m : I → ℕ)

variable {k H R} in
theorem DiscJet.change_congr {m : ℕ} {g g' : DiscJet k H R m} (h : g.factor = g'.factor) :
    g.change = g'.change := by
  rw [DiscJet.change, DiscJet.change, h]

variable {k H R} in
theorem DiscJet.truncate_congr {m n : ℕ} (hmn : m ≤ n) {g g' : DiscJet k H R n}
    (h : g.factor = g'.factor) : (truncate hmn g).factor = (truncate hmn g').factor :=
  congrArg (Units.map _) h

variable {k H R} in
/-- Truncation at the same power. -/
theorem DiscJet.truncate_self {m : ℕ} (h : m ≤ m) (g : DiscJet k H R m) : truncate h g = g := by
  have e (a : TruncatedDisc R m) : TruncatedDisc.truncate h a = a :=
    TruncatedDisc.ext_coeff fun _ hi => TruncatedDisc.coeff_truncate h hi a
  exact DiscJet.ext (Units.ext (e _))
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => e _)))

/-- The families of jets of given orders with one change of the coordinate. -/
def chainJet : Subgroup (∀ i, DiscJet k H R (m i)) where
  carrier := {γ | ∀ i j (h : m j ≤ m i), (DiscJet.truncate h (γ i)).factor = (γ j).factor}
  one_mem' _ _ h := congrArg DiscJet.factor (map_one (DiscJet.truncate h))
  mul_mem' {γ δ} hγ hδ i j h := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, DiscJet.factor_mul, DiscJet.factor_mul, hγ i j h,
      hδ i j h, DiscJet.change_congr (hγ i j h)]
  inv_mem' {γ} hγ i j h := by
    have e (x : DiscJet k H R (m j)) := (DiscJet.factor_mul x x⁻¹).symm.trans
      (congrArg DiscJet.factor (mul_inv_cancel x))
    have hi := e (DiscJet.truncate h (γ i))
    rw [hγ i j h, DiscJet.change_congr (hγ i j h), ← map_inv] at hi
    exact Units.map_injective (γ j).change_bijective.1 (mul_left_cancel (hi.trans (e (γ j)).symm))

variable {k H R S m}

/-- It is enough to compare with a bundle of the highest order. -/
theorem mem_chainJet {i₀ : I} (h₀ : ∀ i, m i ≤ m i₀) {γ : ∀ i, DiscJet k H R (m i)}
    (h : ∀ i, (DiscJet.truncate (h₀ i) (γ i₀)).factor = (γ i).factor) : γ ∈ chainJet k H R m :=
  fun i j hij => (DiscJet.truncate_congr hij (h i)).symm.trans
    ((congrArg DiscJet.factor (DiscJet.truncate_truncate hij (h₀ i) (γ i₀))).trans (h j))

/-- The families over another algebra. -/
def chainJet.map (φ : R →ₐ[k] S) : chainJet k H R m →* chainJet k H S m where
  toFun γ := ⟨fun i => DiscJet.map φ (γ.1 i), fun i j h =>
    (congrArg DiscJet.factor (DiscJet.truncate_map h φ (γ.1 i))).trans
      (congrArg (Units.map _) (γ.2 i j h))⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

variable (k H m)

/-- The groups of families, as a functor. -/
def chainJets : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (chainJet k H R m)
  map f := GrpCat.ofHom (chainJet.map f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun γ => Subtype.ext (funext fun i =>
    DiscJet.map_id (γ.1 i)))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun γ => Subtype.ext (funext fun i =>
    DiscJet.map_comp f.hom g.hom (γ.1 i)))

/-- The jet of one bundle. -/
def chainJets.eval (i : I) : chainJets k H m ⟶ DiscJet.functor k H (m i) where
  app _ := GrpCat.ofHom
    { toFun := fun γ => γ.1 i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The jets of some of the bundles. -/
def chainJets.restrict (φ : J → I) : chainJets k H m ⟶ chainJets k H (m ∘ φ) where
  app _ := GrpCat.ofHom
    { toFun := fun γ => ⟨fun j => γ.1 (φ j), fun i j => γ.2 (φ i) (φ j)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

end Group

section Universal

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {m : ℕ} {R : Type u}
  [CommRing R] [Algebra k R]

/-- Changes of the coordinate are the values of a universal one. -/
theorem factor_map_universal_bijective : Function.Bijective
    fun φ : DiscJet.CoordRing k k m →ₐ[k] R =>
      (DiscJet.map φ (DiscJet.universal k k m)).factor := by
  have h : Function.Bijective (DiscJet.factor : DiscJet k k R m → _) :=
    ⟨fun g g' e => DiscJet.ext e (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))),
      fun u => ⟨⟨u, 1⟩, rfl⟩⟩
  exact h.comp (DiscJet.map_universal_bijective k k m)

/-- Jets of arcs are the values of a universal one. -/
theorem ofAlgHom_map_universalJet_bijective : Function.Bijective fun φ : JetAlgebra k H m →ₐ[k] R =>
    HopfAlgebra.Points.ofAlgHom k H ((TruncatedDisc.map φ).comp (universalJet k H m)) := by
  have h : Function.Bijective (HopfAlgebra.Points.ofAlgHom k H (R := TruncatedDisc R m)) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun x => x.val.ofConv, fun _ => rfl, fun _ => Units.ext rfl⟩
  exact h.comp (Function.bijective_iff_existsUnique _ |>.2 existsUnique_map_comp_universalJet)

end Universal

/-- Pairs of maps from two smooth domains are the values of universal ones into a third. -/
theorem exists_universalPair (k C K : Type u) [Field k] [IsAlgClosed k] [CommRing C] [Algebra k C]
    [CommRing K] [Algebra k K] [Algebra.Smooth k C] [Algebra.Smooth k K] [IsDomain C] [IsDomain K] :
    ∃ (T : CommAlgCat.{u} k) (l : C →ₐ[k] T) (r : K →ₐ[k] T), Algebra.Smooth k T ∧ IsDomain T ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R],
        Function.Bijective fun φ : T →ₐ[k] R => (φ.comp l, φ.comp r) :=
  ⟨.of k (C ⊗[k] K), Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight,
    .comp k C _, LanglandsSatake.isDomain_tensorProduct C K, fun R _ _ =>
      ⟨fun _ _ h => Algebra.TensorProduct.ext congr(($h).1) congr(($h).2), fun f =>
        ⟨Algebra.TensorProduct.productMap f.1 f.2, Prod.ext
          (Algebra.TensorProduct.productMap_left _ _) (AlgHom.ext fun x => by simp)⟩⟩⟩

/-- Families of maps from finitely many smooth domains are the values of universal ones into another
one. -/
theorem exists_universalFamily {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (C : Fin n → CommAlgCat.{u} k) (hs : ∀ a, Algebra.Smooth k (C a)) (hd : ∀ a, IsDomain (C a)) :
    ∃ (K : CommAlgCat.{u} k) (i : ∀ a, C a →ₐ[k] K), Algebra.Smooth k K ∧ IsDomain K ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R],
        Function.Bijective fun (φ : K →ₐ[k] R) a => φ.comp (i a) := by
  induction n with
  | zero =>
    exact ⟨.of k k, finZeroElim, inferInstance, inferInstance, fun R _ _ =>
      ⟨fun φ ψ _ => Subsingleton.elim φ ψ, fun f => ⟨Algebra.ofId k R, funext finZeroElim⟩⟩⟩
  | succ n ih =>
    obtain ⟨K, i, _, _, hi⟩ := ih (fun a => C a.succ) (fun a => hs _) fun a => hd _
    have := hs 0
    have := hd 0
    obtain ⟨T, l, r, hs, hd, hT⟩ := exists_universalPair k (C 0) K
    refine ⟨T, Fin.cons l fun a => r.comp (i a), hs, hd, fun R _ _ =>
      ⟨fun φ ψ h => ?_, fun f => ?_⟩⟩
    · exact (hT R).1 (Prod.ext (congrFun h 0) ((hi R).1 (funext fun a => congrFun h a.succ)))
    · obtain ⟨φ, hφ⟩ := (hi R).2 fun a => f a.succ
      obtain ⟨ψ, hψ⟩ := (hT R).2 (f 0, φ)
      refine ⟨ψ, funext (Fin.cases congr(($hψ).1) fun a => ?_)⟩
      exact (congrArg (AlgHom.comp · (i a)) congr(($hψ).2)).trans (congrFun hφ a)

/-- **Jets of chains are the values of a universal one over a smooth domain.** -/
theorem exists_universalChainJet (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] [IsDomain H] {n : ℕ} (m : Fin (n + 1) → ℕ) :
    ∃ (C : CommAlgCat.{u} k) (g : chainJet k H C m), Algebra.Smooth k C ∧ IsDomain C ∧
      ∀ R : CommAlgCat.{u} k, Function.Bijective fun φ : C →ₐ[k] R => chainJet.map φ g := by
  obtain ⟨i₀, h₀⟩ := Finite.exists_max m
  have := DiscJet.smooth_coordRing k k (m i₀)
  have := DiscJet.isDomain_coordRing k k (m i₀)
  obtain ⟨K, a, hs, hd, ha⟩ := exists_universalFamily
    (fun i => CommAlgCat.of k (JetAlgebra k H (m i))) (fun i => JetAlgebra.smooth k H (m i))
      fun i => JetAlgebra.isDomain_of_smooth k H (m i)
  obtain ⟨C, l, r, hs, hd, hC⟩ := exists_universalPair k (DiscJet.CoordRing k k (m i₀)) K
  let c := DiscJet.map l (DiscJet.universal k k (m i₀))
  let g : chainJet k H C m :=
    ⟨fun i => ⟨(DiscJet.truncate (h₀ i) c).factor, HopfAlgebra.Points.ofAlgHom k H
      ((TruncatedDisc.map (r.comp (a i))).comp (universalJet k H (m i)))⟩, fun i j h =>
        Units.ext (TruncatedDisc.truncate_truncate h (h₀ i) _)⟩
  have hf {R : CommAlgCat.{u} k} (φ : C →ₐ[k] R) (i : Fin (n + 1)) :
      ((chainJet.map φ g).1 i).factor = (DiscJet.truncate (h₀ i)
        (DiscJet.map (φ.comp l) (DiscJet.universal k k (m i₀)))).factor := by
    rw [DiscJet.map_comp, DiscJet.truncate_map]
    rfl
  have hg {R : CommAlgCat.{u} k} (φ : C →ₐ[k] R) (i : Fin (n + 1)) :
      ((chainJet.map φ g).1 i).arc = HopfAlgebra.Points.ofAlgHom k H
        ((TruncatedDisc.map ((φ.comp r).comp (a i))).comp (universalJet k H (m i))) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
      (TruncatedDisc.map_comp (r.comp (a i)) φ (universalJet k H (m i) x)).symm))
  refine ⟨C, g, hs, hd, fun R => ⟨fun φ ψ h => (hC R).1 (Prod.ext ?_ ?_), fun γ => ?_⟩⟩
  · refine factor_map_universal_bijective.1 ?_
    have h' := (hf φ i₀).symm.trans (congr(($h).1 i₀ |>.factor).trans (hf ψ i₀))
    rwa [DiscJet.truncate_self, DiscJet.truncate_self] at h'
  · refine (ha R).1 (funext fun i => ofAlgHom_map_universalJet_bijective.1 ?_)
    exact (hg φ i).symm.trans (congr(($h).1 i |>.arc).trans (hg ψ i))
  · obtain ⟨φ, hφ⟩ := (factor_map_universal_bijective (k := k) (R := R)).2 (γ.1 i₀).factor
    choose f hf' using fun i =>
      (ofAlgHom_map_universalJet_bijective (k := k) (R := R)).2 (γ.1 i).arc
    obtain ⟨ψ, hψ⟩ := (ha R).2 f
    obtain ⟨χ, hχ⟩ := (hC R).2 (φ, ψ)
    refine ⟨χ, Subtype.ext (funext fun i => DiscJet.ext ?_ ?_)⟩
    · rw [hf, show χ.comp l = φ from congr(($hχ).1), ← γ.2 i₀ i (h₀ i)]
      exact congrArg (Units.map _) hφ
    · rw [hg, show χ.comp r = ψ from congr(($hχ).2), show ψ.comp (a i) = f i from congrFun hψ i]
      exact hf' i

end SatakeTheory.OneLabel

end
