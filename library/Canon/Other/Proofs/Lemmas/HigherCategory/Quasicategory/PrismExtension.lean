import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PairingLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHornDual
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

/-!
# Extending prisms ending at an equivalence

In a quasicategory a map on the prism over the boundary of a simplex and on its end `1` extends
to the prism over the simplex as soon as the edge traced by the last vertex is an equivalence: the
prism is built from inner horns and from horns of last index whose last edge is that one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {n d : ℕ}

/-- A simplex outside the end `1` and the prism over the boundary visits time `0` and every
vertex. -/
theorem exists_eq_zero_of_notMem_unionProd (z : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋d⦌)
    (hz : z ∉ ((Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[n]).obj _) :
    (∃ k, stdSimplex.asOrderHom z.1 k = 0) ∧
      ∀ c, ∃ k, stdSimplex.asOrderHom z.2 k = c := by
  constructor
  · by_contra h
    push Not at h
    exact hz (Or.inr ⟨mem_horn_of_missing _ 0 (by decide) h, trivial⟩)
  · by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := h
    refine hz (Or.inl ⟨trivial, fun hs ↦ ?_⟩)
    obtain ⟨k, hk⟩ := hs c
    exact hc k hk

/-- The horns building the prism from the end `1` have positive index, and those of last index
have as last edge the one traced by the last vertex. -/
theorem prism_horn_index (T : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋d + 1⦌)
    (hT : T ∈ ((Δ[1] : SSet.{u}) ⊗ Δ[n]).nonDegenerate _) (i : Fin (d + 2))
    (hi : ((Δ[1] : SSet.{u}) ⊗ Δ[n]).δ i T ∉
      ((Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd ∂Δ[n]).obj _) :
    i ≠ 0 ∧ (i = Fin.last (d + 1) →
      stdSimplex.asOrderHom T.1 (Fin.last d).castSucc = 0 ∧
      stdSimplex.asOrderHom T.1 (Fin.last (d + 1)) = 1 ∧
      stdSimplex.asOrderHom T.2 (Fin.last d).castSucc = Fin.last n ∧
      stdSimplex.asOrderHom T.2 (Fin.last (d + 1)) = Fin.last n) := by
  obtain ⟨⟨k₀, hk₀⟩, hs⟩ := exists_eq_zero_of_notMem_unionProd _ hi
  have hk₀' : stdSimplex.asOrderHom T.1 (i.succAbove k₀) = 0 := hk₀
  have hs' : ∀ c, ∃ k, stdSimplex.asOrderHom T.2 (i.succAbove k) = c := hs
  have hmono := (prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv _).1 hT
  have hne : ∀ a b : Fin (d + 2), a < b →
      stdSimplex.asOrderHom T.1 a = stdSimplex.asOrderHom T.1 b →
        stdSimplex.asOrderHom T.2 a = stdSimplex.asOrderHom T.2 b → False :=
    fun a b hab h₁ h₂ ↦ (hmono hab).ne (Prod.ext h₁ h₂)
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨k₁, hk₁⟩ := hs' 0
    rw [Fin.succAbove_zero] at hk₀' hk₁
    have h₁ : stdSimplex.asOrderHom T.1 (Fin.succ 0) = 0 :=
      Fin.le_zero_iff.1 (((stdSimplex.asOrderHom T.1).monotone
        (Fin.succ_le_succ_iff.2 (Fin.zero_le k₀))).trans_eq hk₀')
    have h₂ : stdSimplex.asOrderHom T.2 (Fin.succ 0) = 0 :=
      Fin.le_zero_iff.1 (((stdSimplex.asOrderHom T.2).monotone
        (Fin.succ_le_succ_iff.2 (Fin.zero_le k₁))).trans_eq hk₁)
    refine hne 0 (Fin.succ 0) (Fin.succ_pos _) ?_ ?_
    · rw [h₁]
      exact Fin.le_zero_iff.1
        (((stdSimplex.asOrderHom T.1).monotone (Fin.zero_le _)).trans_eq h₁)
    · rw [h₂]
      exact Fin.le_zero_iff.1
        (((stdSimplex.asOrderHom T.2).monotone (Fin.zero_le _)).trans_eq h₂)
  · rintro rfl
    obtain ⟨k₁, hk₁⟩ := hs' (Fin.last n)
    rw [Fin.succAbove_last] at hk₀' hk₁
    have h₂ : stdSimplex.asOrderHom T.2 (Fin.last d).castSucc = Fin.last n :=
      Fin.last_le_iff.1 (hk₁.symm.trans_le ((stdSimplex.asOrderHom T.2).monotone
        (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last k₁))))
    have h₂' : stdSimplex.asOrderHom T.2 (Fin.last (d + 1)) = Fin.last n :=
      Fin.last_le_iff.1 (h₂.symm.trans_le ((stdSimplex.asOrderHom T.2).monotone (Fin.le_last _)))
    have h₁ : stdSimplex.asOrderHom T.1 (Fin.last d).castSucc ≠
        stdSimplex.asOrderHom T.1 (Fin.last (d + 1)) :=
      fun h ↦ hne _ _ (Fin.castSucc_lt_last _) h (h₂.trans h₂'.symm)
    have hle := (stdSimplex.asOrderHom T.1).monotone (Fin.le_last (Fin.last d).castSucc)
    refine ⟨?_, ?_, h₂, h₂'⟩ <;>
    · revert h₁ hle
      generalize stdSimplex.asOrderHom T.1 (Fin.last d).castSucc = a
      generalize stdSimplex.asOrderHom T.1 (Fin.last (d + 1)) = b
      fin_cases a <;> fin_cases b <;> simp

/-- A map on the prism over a boundary and on its end `1` extends to the prism, if the edge
traced by the last vertex is an equivalence. -/
theorem exists_extension_prism {X : SSet.{u}} [Quasicategory X] {m : ℕ}
    (K : (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (g : (Δ[m + 1] : SSet.{u}) ⟶ X)
    (hK : ι₁ ≫ K = ∂Δ[m + 1].ι ≫ g)
    (he : ∀ v : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌,
      stdSimplex.asOrderHom v.1 0 = Fin.last (m + 1) →
      IsEquivalenceEdge_o (Edge.mk' (K.app _ ((∂Δ[m + 1] : SSet.{u}).σ 0 v, stdSimplex.objMk₁ 1)))) :
    ∃ L : (Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ X, ι₁ ≫ L = g ∧ ∂Δ[m + 1].ι ▷ Δ[1] ≫ L = K := by
  let H : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 1]
  have hH : ∀ {k} (x : (H : SSet.{u}).obj k), ∀ l, stdSimplex.asOrderHom x.1 l = 1 := fun x l ↦ by
    obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn x.2
    have := h l
    revert this hc
    generalize stdSimplex.asOrderHom x.1 l = z
    fin_cases c <;> fin_cases z <;> simp
  have w : H.ι ▷ (∂Δ[m + 1] : SSet.{u}) ≫ (β_ _ _).hom ≫ K =
      (H : SSet.{u}) ◁ ∂Δ[m + 1].ι ≫ snd _ _ ≫ g := by
    refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦ ?_
    refine Eq.trans (congrArg (K.app k) (Prod.ext rfl (stdSimplex.ext _ _ fun l ↦ ?_) :
      ((y, x.1) : ((∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1]).obj k) = ι₁.app k y)) ?_
    · exact hH x l
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hK k) y
  have pw := Subcomplex.unionProd.isPushout H (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex)
  let f := pw.desc ((β_ _ _).hom ≫ K) (snd _ _ ≫ g) w
  have key : ∀ (d : ℕ) (T : ((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]) _⦋d + 1⦌), 0 < d →
      stdSimplex.asOrderHom T.1 (Fin.last d).castSucc = 0 →
      stdSimplex.asOrderHom T.1 (Fin.last (d + 1)) = 1 →
      stdSimplex.asOrderHom T.2 (Fin.last d).castSucc = Fin.last (m + 1) →
      stdSimplex.asOrderHom T.2 (Fin.last (d + 1)) = Fin.last (m + 1) →
      ∀ σ : (Λ[d + 1, Fin.last (d + 1)] : SSet.{u}) ⟶ X,
        (∀ g₀ hg₀ (hA : ((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]).map g₀.op T ∈ (H.unionProd ∂Δ[m + 1]).obj _),
          σ.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.symm g₀, hg₀⟩ = f.app _ ⟨_, hA⟩) →
        ∃ τ : (Δ[d + 1] : SSet.{u}) ⟶ X,
          (Λ[d + 1, Fin.last (d + 1)] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ≫ τ = σ := by
    intro d T hd a₀ a₁ b₀ b₁ σ hσ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hd
    let g₀ : (⦋1⦌ : SimplexCategory) ⟶ ⦋k + 2⦌ :=
      SimplexCategory.mkOfLe (Fin.last (k + 1)).castSucc (Fin.last (k + 2)) (Fin.le_last _)
    have hg₀ : stdSimplex.objEquiv.symm g₀ ∈
        (Λ[k + 2, Fin.last (k + 2)] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
      mem_horn_of_missing _ 0 (Fin.ext_iff.not.2 (by simp)) fun l e ↦ by
        have e' : (g₀.toOrderHom l : ℕ) = 0 := congrArg Fin.val e
        fin_cases l
        · exact Nat.succ_ne_zero k e'
        · exact Nat.succ_ne_zero (k + 1) e'
    let v : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)), by
      rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩
    have hT : ((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]).map g₀.op T =
        (stdSimplex.objMk₁ 1, (Δ[m + 1] : SSet.{u}).σ 0 v.1) :=
      Prod.ext (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> [exact a₀; exact a₁])
        (stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> [exact b₀; exact b₁])
    have hA : ((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]).map g₀.op T ∈
        (H.unionProd ∂Δ[m + 1]).obj _ := by
      rw [hT]
      exact Or.inl ⟨trivial, ((∂Δ[m + 1] : SSet.{u}).σ 0 v).2⟩
    refine exists_filler_horn_last_of_isEquivalenceEdge σ ⟨_, hg₀⟩ rfl rfl
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (he v rfl))
    rw [Edge.mk'_edge, Edge.mk'_edge, hσ g₀ hg₀ hA]
    refine Eq.trans ?_ (congrArg (f.app _) (Subtype.ext hT.symm :
      ((Subcomplex.unionProd.ι₁ H ∂Δ[m + 1]).app _
        (stdSimplex.objMk₁ 1, (∂Δ[m + 1] : SSet.{u}).σ 0 v)) = ⟨_, hA⟩))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pw.inl_desc _ _ w) (op ⦋1⦌))
      ((stdSimplex.objMk₁ 1, (∂Δ[m + 1] : SSet.{u}).σ 0 v) :
        ((Δ[1] : SSet.{u}) ⊗ (∂Δ[m + 1] : SSet.{u})) _⦋1⦌)).symm
  obtain ⟨φ, hφ, -⟩ :=
    (prodStdSimplex.pairing.{u} (1 : Fin 2) (m + 1)).exists_lift_of_horns
      (F := terminal.from X) f (terminal.from _) (terminal.hom_ext _ _)
      fun x σ v' _ hσ ↦ by
    suffices ∃ τ : (Δ[x.1.dim + 1] : SSet.{u}) ⟶ X, _ ≫ τ = σ from
      this.imp fun τ hτ ↦ ⟨hτ, terminal.hom_ext _ _⟩
    let P := prodStdSimplex.pairing.{u} (1 : Fin 2) (m + 1)
    let T := (P.p x).1.cast (P.isUniquelyCodimOneFace x).dim_eq
    obtain ⟨h₀, hlast⟩ := prism_horn_index T.simplex T.nonDegenerate
      ((P.isUniquelyCodimOneFace x).index rfl) (by
        rw [show (((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]).δ _ T.simplex) = _ from
          (P.isUniquelyCodimOneFace x).δ_index rfl]
        exact x.1.notMem)
    rcases lt_or_eq_of_le (Fin.le_last ((P.isUniquelyCodimOneFace x).index rfl)) with h | h
    · obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 h₀) h σ
      exact ⟨τ, hτ.symm⟩
    generalize hidx : (P.isUniquelyCodimOneFace x).index rfl = i at σ hσ h hlast ⊢
    subst h
    obtain ⟨a₀, a₁, b₀, b₁⟩ := hlast rfl
    exact key _ T.simplex (Nat.pos_of_ne_zero fun h0 ↦ (x.1.cast h0).notMem
      (Or.inl ⟨trivial, by rw [boundary_obj_eq_univ 0 (m + 1)]; trivial⟩)) a₀ a₁ b₀ b₁ σ hσ
  refine ⟨(β_ _ _).hom ≫ φ, ?_, ?_⟩
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    have h1 : (stdSimplex.const 1 1 k : (Δ[1] : SSet.{u}).obj k) ∈ H.obj k :=
      mem_horn_of_missing _ 0 (by decide) fun _ ↦ one_ne_zero
    let z : ((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]).obj k := (stdSimplex.const 1 1 k, y)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ k) ⟨z, Or.inr ⟨h1, trivial⟩⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pw.inr_desc _ _ w) k)
        ((⟨_, h1⟩, y) : ((H : SSet.{u}) ⊗ Δ[m + 1]).obj k))
  · refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, x⟩ ↦ ?_
    let z : ((Δ[1] : SSet.{u}) ⊗ Δ[m + 1]).obj k := (x, y.1)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ k) ⟨z, Or.inl ⟨trivial, y.2⟩⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pw.inl_desc _ _ w) k)
        ((x, y) : ((Δ[1] : SSet.{u}) ⊗ (∂Δ[m + 1] : SSet.{u})).obj k))

end SSet
