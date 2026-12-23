import Canon.AlgebraicGeometry.Group.Cocharacter
import Canon.AlgebraicGeometry.Group.Unipotent
import Canon.LinearAlgebraicGroup.Basic
import Canon.NumberTheory.Automorphic.LocallySymmetric.Neat
import Canon.NumberTheory.Automorphic.Generic

open CategoryTheory IsDedekindDomain
open scoped TensorProduct

noncomputable section

namespace LinearAlgebraicGroup

variable {N : ℕ} (G : LinearAlgebraicGroup N)

abbrev GloballySymmetricSpace (K : MaximalCompactSubgroup (G.points ℝ)) : Type :=
  G.SymmetricSpace K.toSubgroup

abbrev LocallySymmetricQuotient (Γ : Subgroup (G.points ℚ))
    (K : MaximalCompactSubgroup (G.points ℝ)) : Type :=
  MulAction.orbitRel.Quotient (Γ.map (G.pointsMap (Algebra.ofId ℚ ℝ))) (G.GloballySymmetricSpace K)

abbrev AdelicDoubleCosetSpace (K : MaximalCompactSubgroup (G.points ℝ))
    (Kf : Subgroup (G.points (FiniteAdeleRing ℤ ℚ))) : Type :=
  G.ShimuraManifold K.toSubgroup Kf

def sqCharacterKernel : Subgroup (G.points ℝ) :=
  ⨅ χ : AlgebraicGroup.Character G.toGroupFunctor,
    ((powMonoidHom 2 : ℝˣ →* ℝˣ).comp (χ.app (.of ℚ ℝ))).ker

/-- The **Langlands decomposition** `P = U A M` of the group `P` of real points of a rational
parabolic subgroup, with respect to a maximal compact subgroup `K` of `G(ℝ)`. The group `G` is
connected and reductive.

A rational cocharacter `µ` of `G` gives the parabolic subgroup of all `g` for which `µ(t) g µ(t)⁻¹`
has a limit as `t` tends to `0`, and its Levi subgroup, the centraliser of `µ`. Every rational
parabolic subgroup of `G` arises in this way. Here the Levi subgroup `L` stands for the quotient of
`P` by its unipotent radical `U`. The Cartan involution of `K` picks out one lift of `L(ℝ)` to `P`,
which need not be the inclusion, and `A` and `M` are the images under this lift of the split
component of `L` and of the common kernel of the squares of the rational characters of `L`. -/
structure LanglandsDecomposition (K : MaximalCompactSubgroup (G.points ℝ))
    (P : Subgroup (G.points ℝ)) (L : LinearAlgebraicGroup N) where
  /-- The group `G` is reductive. -/
  isReductive : IsReductive (G.points ℂ)
  /-- The group `G` is connected. -/
  isConnected : @IsConnected _ (zariskiTopology (Fin N) ℂ) (G.points ℂ : Set (GL (Fin N) ℂ))
  /-- `P` is the group of real points of a rational parabolic subgroup with Levi subgroup `L`. -/
  exists_cocharacter : ∃ μ : AlgebraicTorus.weilRestrictionGm (F := ℚ) ℚ ⋙
      forget₂ CommGrpCat GrpCat ⟶ G.toGroupFunctor,
    P = AlgebraicGroup.cocharacterParabolic μ (.of ℚ ℝ) ∧ ∀ A : CommAlgCat.{0} ℚ,
      L.points A = (AlgebraicGroup.cocharacterLevi μ A).map (G.points A).subtype
  /-- The projection of `P` onto its Levi quotient. -/
  levi : P →* L.points ℝ
  /-- The projection is the identity on `L(ℝ)`. -/
  levi_eq : ∀ (p : P) (l : L.points ℝ), ((p : G.points ℝ) : GL (Fin N) ℝ) = l → levi p = l
  /-- The kernel of the projection is unipotent. -/
  isUnipotent : ∀ p : P, levi p = 1 →
    IsUnipotent (((p : G.points ℝ) : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)
  /-- The Cartan involution of `G(ℝ)` that belongs to `K`. -/
  cartan : G.points ℝ ≃* G.points ℝ
  cartan_cartan : ∀ g, cartan (cartan g) = g
  /-- The Cartan involution is algebraic. -/
  cartan_regular : ∀ i j, ∃ f ∈ regularFunctions (Fin N) ℝ, ∀ g : G.points ℝ,
    ((cartan g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) i j = f g
  /-- Its fixed points are the elements of `K`. -/
  cartan_eq_self : ∀ g, cartan g = g ↔ g ∈ K.toSubgroup
  /-- The lift of the Levi quotient to `P` that is stable under the Cartan involution. -/
  lift : L.points ℝ →* P
  levi_lift : ∀ l, levi (lift l) = l
  cartan_lift : ∀ l, ∃ l', cartan (lift l) = lift l'
  /-- The projection of `L(ℝ)` onto its split component. -/
  splitProj : L.points ℝ →* L.splitComponent
  splitProj_coe : ∀ a : L.splitComponent, splitProj a = a
  splitProj_eq_one : ∀ l, splitProj l = 1 ↔ l ∈ L.sqCharacterKernel
  /-- The intersection of `K` and `P` lies in the lift of `L.sqCharacterKernel`. -/
  inf_le : ∀ p : P, (p : G.points ℝ) ∈ K.toSubgroup → ∃ m ∈ L.sqCharacterKernel, lift m = p

namespace LanglandsDecomposition

variable {G} {K : MaximalCompactSubgroup (G.points ℝ)} {P : Subgroup (G.points ℝ)}
  {L : LinearAlgebraicGroup N} (D : G.LanglandsDecomposition K P L)

/-- The unipotent radical `U` of the parabolic subgroup `P`. -/
def unipotentRadical : Subgroup (G.points ℝ) :=
  D.levi.ker.map P.subtype

/-- The split part `A` of the parabolic subgroup `P`. -/
def splitPart : Subgroup (G.points ℝ) :=
  L.splitComponent.map (P.subtype.comp D.lift)

/-- The reductive part `M` of the parabolic subgroup `P`. -/
def reductivePart : Subgroup (G.points ℝ) :=
  L.sqCharacterKernel.map (P.subtype.comp D.lift)

/-- The function on the quotient of `P` by its intersection with `K` that is given by a character of
the split part. -/
def rootFunction (α : D.splitPart →* ℝˣ) : P ⧸ K.toSubgroup.subgroupOf P → ℝ :=
  Quotient.lift (fun p => ((α ((P.subtype.comp D.lift).subgroupMap L.splitComponent
      (D.splitProj (D.levi p))) : ℝˣ) : ℝ)) fun p q hpq => by
    obtain ⟨m, hm, hpm⟩ :=
      D.inf_le _ (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hpq))
    have h1 : D.splitProj (D.levi (p⁻¹ * q)) = 1 := by
      rw [← hpm, D.levi_lift, (D.splitProj_eq_one m).mpr hm]
    have h3 : D.splitProj (D.levi q) = D.splitProj (D.levi p) := by
      rw [show q = p * (p⁻¹ * q) by group, map_mul D.levi p (p⁻¹ * q),
        map_mul D.splitProj (D.levi p) (D.levi (p⁻¹ * q)), h1, mul_one]
    exact congrArg (fun y => ((α ((P.subtype.comp D.lift).subgroupMap L.splitComponent y) : ℝˣ) :
      ℝ)) h3.symm

/-- The geodesic action of the split component on the quotient of `P` by its intersection with `K`:
right translation by the lift. -/
def geodesicAction (x : P ⧸ K.toSubgroup.subgroupOf P) (a : L.splitComponent) :
    P ⧸ K.toSubgroup.subgroupOf P :=
  Quotient.map' (· * D.lift a) (fun p q hpq => by
    rw [QuotientGroup.leftRel_apply] at hpq ⊢
    obtain ⟨m, hm, hpm⟩ := D.inf_le _ (Subgroup.mem_subgroupOf.mp hpq)
    have hle : L.splitComponent ≤ Subgroup.centralizer {m} := by
      refine Subgroup.map_le_iff_le_comap.mpr ((Subgroup.closure_le _).mpr ?_)
      rintro _ ⟨c, t, -, rfl⟩
      have h : Commute (L.pointsMap (A := CommAlgCat.of ℚ (ℚ ⊗[ℚ] ℝ))
          (Algebra.TensorProduct.lid ℚ ℝ).toAlgHom (c.app (.of ℚ ℝ) t)) m :=
        (c.app_mem_center (.of ℚ ℝ) t).2 (.of ℚ ℝ)
          (CommAlgCat.ofHom (Algebra.TensorProduct.lid ℚ ℝ).toAlgHom) m trivial
      exact Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_singleton_iff.mpr h.eq)
    have hb : Commute (D.lift a) (p⁻¹ * q) :=
      hpm ▸ Commute.map (show Commute (a : L.points ℝ) m from
        Subgroup.mem_centralizer_singleton_iff.mp (hle a.2)) D.lift
    rwa [mul_inv_rev, mul_assoc, ← mul_assoc p⁻¹, ← hb.eq, inv_mul_cancel_left]) x

end LanglandsDecomposition

def relativeSimpleRoots {A₀ A : Subgroup (G.points ℝ)} (h : A ≤ A₀) (Δ : Set (A₀ →* ℝˣ)) :
    Set (A →* ℝˣ) :=
  {β | β ≠ 1 ∧ ∃ α ∈ Δ, α.comp (Subgroup.inclusion h) = β}

end LinearAlgebraicGroup
