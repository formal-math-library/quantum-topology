/-
The cube of the lift cell with the comparisons of two successive passings.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares

/-!
# The cube of the lift cell

Along a module 2-functor `F` the comparison of two successive actions, the lift cells, the three
passings and the naturalities of the sides form a commuting cube. Read from the lift cells it is
the law that makes the lift cell a modification of module transformations.

* `FarTopology.Fusion.core_cubeLaw`, `FarTopology.Fusion.core_liftLaw`: the pastings.
* `FarTopology.Fusion.legsComm_liftLaw`: the law.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Core

variable {D : Type u} [Bicategory.{w, v} D]

/-- The two pastings of a cube, with one read backwards, agree on the cells of its sides. -/
theorem core_liftLaw {a a₁ a₂ a₃ a₄ a₅ b₁ b₂ d₁ d₂ d₃ d₄ p p' p'' q s W : D}
    {tx : a ⟶ a₁} {ty : a₁ ⟶ a₂} {jc : a₂ ⟶ q} {j₀ : a ⟶ p} {tw : p ⟶ q} {ay : a₂ ⟶ a₃}
    {jd : a₃ ⟶ s} {axy : q ⟶ s} {pxy : s ⟶ W} {b : a₃ ⟶ a₄} {bx : a₄ ⟶ a₅} {Jd : a₅ ⟶ W}
    {q₀ : p ⟶ p'} {r : p' ⟶ p''} {T : p'' ⟶ W} {g : a₁ ⟶ b₁} {g' : b₁ ⟶ b₂} {U : b₂ ⟶ a₄}
    {k : a ⟶ d₁} {tx' : d₁ ⟶ b₁} {k' : d₁ ⟶ d₂} {r' : d₂ ⟶ d₃} {Tx : d₃ ⟶ d₄} {h : b₂ ⟶ d₄}
    {Ty : d₄ ⟶ a₅} {Jc : d₂ ⟶ p'} {V : d₃ ⟶ p''}
    (κB : (tx ≫ ty) ≫ jc ≅ j₀ ≫ tw) (κA : (Tx ≫ Ty) ≫ Jd ≅ V ≫ T)
    (Pxy : tw ≫ axy ≫ pxy ≅ (q₀ ≫ r) ≫ T) (Py : ty ≫ ay ≫ b ≅ (g ≫ g') ≫ U)
    (Px : tx' ≫ g' ≫ h ≅ (k' ≫ r') ≫ Tx) (Ntx : tx ≫ g ≅ k ≫ tx')
    (Nx : U ≫ bx ≅ h ≫ Ty) (Nj : jc ≫ axy ≅ ay ≫ jd) (Nr : Jc ≫ r ≅ r' ≫ V)
    (Γc : j₀ ≫ q₀ ≅ (k ≫ k') ≫ Jc) (Γd : jd ≫ pxy ≅ (b ≫ bx) ≫ Jd)
    (hH : κB.hom ▷ (axy ≫ pxy) ⊗≫ j₀ ◁ Pxy.hom ⊗≫ Γc.hom ▷ (r ≫ T) ⊗≫
        (k ≫ k') ◁ Nr.hom ▷ T ⊗≫ 𝟙 ((k ≫ k' ≫ r') ≫ V ≫ T) =
      𝟙 _ ⊗≫ (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
        tx ◁ Py.hom ▷ (bx ≫ Jd) ⊗≫ (tx ≫ g ≫ g') ◁ Nx.hom ▷ Jd ⊗≫
        Ntx.hom ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫ k ◁ Px.hom ▷ (Ty ≫ Jd) ⊗≫
        (k ≫ k' ≫ r') ◁ κA.hom ⊗≫ 𝟙 ((k ≫ k' ≫ r') ≫ V ≫ T)) :
    LegsComm
      (sqVPaste
        (pasteNat κB.symm Nj : j₀ ≫ tw ≫ axy ≅ ((tx ≫ ty) ≫ ay) ≫ jd)
        ((α_ q₀ r T).symm ≪≫ Pxy.symm ≪≫ (α_ tw axy pxy).symm :
          q₀ ≫ r ≫ T ≅ (tw ≫ axy) ≫ pxy))
      (sqVPaste
        (whiskerLeftIso k (α_ tx' g' U) ≪≫
          pasteNat Ntx.symm ((α_ g g' U).symm ≪≫ Py.symm ≪≫ (α_ ty ay b).symm) ≪≫
          whiskerRightIso (α_ tx ty ay).symm b :
          k ≫ (tx' ≫ g') ≫ U ≅ ((tx ≫ ty) ≫ ay) ≫ b)
        (sqVPaste
          (whiskerLeftIso k' (α_ r' Tx Ty) ≪≫ whiskerLeftIso k' (α_ r' Tx Ty).symm ≪≫
            pasteNat ((α_ k' r' Tx).symm ≪≫ Px.symm ≪≫ (α_ tx' g' h).symm) Nx.symm :
            k' ≫ (r' ≫ Tx) ≫ Ty ≅ ((tx' ≫ g') ≫ U) ≫ bx)
          (pasteNat Nr κA.symm ≪≫ whiskerRightIso (α_ r' Tx Ty).symm Jd :
            Jc ≫ r ≫ T ≅ ((r' ≫ Tx) ≫ Ty) ≫ Jd)))
      (Γc.hom ≫ (α_ k k' Jc).hom) (Γd.hom ≫ (α_ b bx Jd).hom) := by
  unfold LegsComm
  simp only [sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ Γc.hom ▷ (r ≫ T) ⊗≫ (k ≫ k') ◁ Nr.hom ▷ T ⊗≫ (k ≫ k' ≫ r') ◁ κA.inv ⊗≫
          k ◁ Px.inv ▷ (Ty ≫ Jd) ⊗≫ ((k ≫ tx') ◁ (g' ◁ Nx.inv ▷ Jd) ≫
            Ntx.inv ▷ (g' ≫ (U ≫ bx) ≫ Jd)) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ (Pxy.inv ≫ Pxy.hom) ⊗≫ Γc.hom ▷ (r ≫ T) ⊗≫ (k ≫ k') ◁ Nr.hom ▷ T ⊗≫
          (k ≫ k' ≫ r') ◁ κA.inv ⊗≫
          k ◁ Px.inv ▷ (Ty ≫ Jd) ⊗≫ Ntx.inv ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫
          (tx ≫ g) ◁ (g' ◁ Nx.inv ▷ Jd) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ (κB.inv ≫ κB.hom) ▷ (axy ≫ pxy) ⊗≫ j₀ ◁ Pxy.hom ⊗≫
          Γc.hom ▷ (r ≫ T) ⊗≫ (k ≫ k') ◁ Nr.hom ▷ T ⊗≫ 𝟙 ((k ≫ k' ≫ r') ≫ V ≫ T) ⊗≫
          (k ≫ k' ≫ r') ◁ κA.inv ⊗≫
          k ◁ Px.inv ▷ (Ty ≫ Jd) ⊗≫ Ntx.inv ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫
          (tx ≫ g) ◁ (g' ◁ Nx.inv ▷ Jd) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id κB]; bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ κB.inv ▷ (axy ≫ pxy) ⊗≫
          (κB.hom ▷ (axy ≫ pxy) ⊗≫ j₀ ◁ Pxy.hom ⊗≫
            Γc.hom ▷ (r ≫ T) ⊗≫ (k ≫ k') ◁ Nr.hom ▷ T ⊗≫ 𝟙 ((k ≫ k' ≫ r') ≫ V ≫ T)) ⊗≫
          (k ≫ k' ≫ r') ◁ κA.inv ⊗≫
          k ◁ Px.inv ▷ (Ty ≫ Jd) ⊗≫ Ntx.inv ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫
          (tx ≫ g) ◁ (g' ◁ Nx.inv ▷ Jd) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ κB.inv ▷ (axy ≫ pxy) ⊗≫
          (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
          tx ◁ Py.hom ▷ (bx ≫ Jd) ⊗≫ (tx ≫ g ≫ g') ◁ Nx.hom ▷ Jd ⊗≫
          Ntx.hom ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫ k ◁ Px.hom ▷ (Ty ≫ Jd) ⊗≫
          (k ≫ k' ≫ r') ◁ (κA.hom ≫ κA.inv) ⊗≫
          k ◁ Px.inv ▷ (Ty ≫ Jd) ⊗≫ Ntx.inv ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫
          (tx ≫ g) ◁ (g' ◁ Nx.inv ▷ Jd) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [hH]; bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ κB.inv ▷ (axy ≫ pxy) ⊗≫
          (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
          tx ◁ Py.hom ▷ (bx ≫ Jd) ⊗≫ (tx ≫ g ≫ g') ◁ Nx.hom ▷ Jd ⊗≫
          Ntx.hom ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫ k ◁ (Px.hom ≫ Px.inv) ▷ (Ty ≫ Jd) ⊗≫
          Ntx.inv ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫
          (tx ≫ g) ◁ (g' ◁ Nx.inv ▷ Jd) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id κA]; bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ κB.inv ▷ (axy ≫ pxy) ⊗≫
          (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
          tx ◁ Py.hom ▷ (bx ≫ Jd) ⊗≫ (tx ≫ g ≫ g') ◁ Nx.hom ▷ Jd ⊗≫
          (Ntx.hom ≫ Ntx.inv) ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫
          (tx ≫ g) ◁ (g' ◁ Nx.inv ▷ Jd) ⊗≫ tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id Px]; bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ κB.inv ▷ (axy ≫ pxy) ⊗≫
          (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
          tx ◁ Py.hom ▷ (bx ≫ Jd) ⊗≫ (tx ≫ g ≫ g') ◁ (Nx.hom ≫ Nx.inv) ▷ Jd ⊗≫
          tx ◁ Py.inv ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id Ntx]; bicategory
    _ = 𝟙 _ ⊗≫ j₀ ◁ Pxy.inv ⊗≫ κB.inv ▷ (axy ≫ pxy) ⊗≫
          (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
          tx ◁ (Py.hom ≫ Py.inv) ▷ (bx ≫ Jd) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id Nx]; bicategory
    _ = _ := by rw [Iso.hom_inv_id Py]; bicategory


/-- The cube over the ends as an equation of pastings. -/
theorem core_cubeLaw {a a₁ a₂ a₃ a₄ a₅ b₁ b₂ d₁ d₂ d₃ d₄ p p' p'' q s W : D}
    {tx : a ⟶ a₁} {ty : a₁ ⟶ a₂} {jc : a₂ ⟶ q} {j₀ : a ⟶ p} {tw : p ⟶ q} {ay : a₂ ⟶ a₃}
    {jd : a₃ ⟶ s} {axy : q ⟶ s} {pxy : s ⟶ W} {b : a₃ ⟶ a₄} {bx : a₄ ⟶ a₅} {Jd : a₅ ⟶ W}
    {q₀ : p ⟶ p'} {r : p' ⟶ p''} {T : p'' ⟶ W} {g : a₁ ⟶ b₁} {g' : b₁ ⟶ b₂} {U : b₂ ⟶ a₄}
    {k : a ⟶ d₁} {tx' : d₁ ⟶ b₁} {k' : d₁ ⟶ d₂} {r' : d₂ ⟶ d₃} {Tx : d₃ ⟶ d₄} {h : b₂ ⟶ d₄}
    {Ty : d₄ ⟶ a₅} {Jc : d₂ ⟶ p'} {V : d₃ ⟶ p''}
    {κB : (tx ≫ ty) ≫ jc ≅ j₀ ≫ tw} {κA : (Tx ≫ Ty) ≫ Jd ≅ V ≫ T}
    {Pxy : tw ≫ axy ≫ pxy ≅ (q₀ ≫ r) ≫ T} {Py : ty ≫ ay ≫ b ≅ (g ≫ g') ≫ U}
    {Px : tx' ≫ g' ≫ h ≅ (k' ≫ r') ≫ Tx} {Ntx : tx ≫ g ≅ k ≫ tx'}
    {Nx : U ≫ bx ≅ h ≫ Ty} {Nj : jc ≫ axy ≅ ay ≫ jd} {Nr : Jc ≫ r ≅ r' ≫ V}
    {Γc : j₀ ≫ q₀ ≅ (k ≫ k') ≫ Jc} {Γd : jd ≫ pxy ≅ (b ≫ bx) ≫ Jd}
    (hc : LegsComm
      (sqVPaste (sqVPaste (pasteNat Ntx Px)
        (conjSquare (pasteNat Py Nx) (α_ g g' h) (α_ ay b bx))) (pasteNat Nj Γd))
      (sqVPaste (conjSquare (pasteNat Γc Nr) (α_ k k' r') (Iso.refl _)) Pxy) κB.hom κA.hom) :
    κB.hom ▷ (axy ≫ pxy) ⊗≫ j₀ ◁ Pxy.hom ⊗≫ Γc.hom ▷ (r ≫ T) ⊗≫
        (k ≫ k') ◁ Nr.hom ▷ T ⊗≫ 𝟙 ((k ≫ k' ≫ r') ≫ V ≫ T) =
      𝟙 _ ⊗≫ (tx ≫ ty) ◁ Nj.hom ▷ pxy ⊗≫ (tx ≫ ty ≫ ay) ◁ Γd.hom ⊗≫
        tx ◁ Py.hom ▷ (bx ≫ Jd) ⊗≫ (tx ≫ g ≫ g') ◁ Nx.hom ▷ Jd ⊗≫
        Ntx.hom ▷ (g' ≫ h ≫ Ty ≫ Jd) ⊗≫ k ◁ Px.hom ▷ (Ty ≫ Jd) ⊗≫
        (k ≫ k' ≫ r') ◁ κA.hom ⊗≫ 𝟙 ((k ≫ k' ≫ r') ≫ V ≫ T) := by
  unfold LegsComm at hc
  simp only [sqVPaste, pasteNat, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at hc
  refine Eq.trans (Eq.trans ?_ hc) ?_ <;> bicategory

/-- A conjugate of a first square splits off a pasting. -/
theorem pasteNat_conjSquare_left {a a' b b' c c' : D} {u : a ⟶ a'} {v : b ⟶ b'} {w₀ : c ⟶ c'}
    {x₁ x₂ : a ⟶ b} {x₁' x₂' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} (n : u ≫ x₁' ≅ x₁ ≫ v)
    (m : v ≫ y' ≅ y ≫ w₀) (e : x₁ ≅ x₂) (e' : x₁' ≅ x₂') :
    pasteNat (conjSquare n e e') m =
      conjSquare (pasteNat n m) (whiskerRightIso e y) (whiskerRightIso e' y') := by
  ext
  simp only [pasteNat, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ e'.inv) ▷ y' ⊗≫ n.hom ▷ y' ⊗≫
          (e.hom ▷ (v ≫ y') ≫ x₂ ◁ m.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A pasting from a split first square, with both ends split. -/
theorem pasteNat_eq_conjSquare_split {a a' b b' c c' o o' : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {w₀ : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {p : a ⟶ o}
    {q : o ⟶ b} {p' : a' ⟶ o'} {q' : o' ⟶ b'} (n : u ≫ x₁' ≅ x₁ ≫ v) (m : v ≫ y' ≅ y ≫ w₀)
    (g : x₁ ≅ p ≫ q) (g' : x₁' ≅ p' ≫ q') :
    pasteNat n m =
      conjSquare (conjSquare (pasteNat (conjSquare n g g') m) (α_ p q y) (α_ p' q' y'))
        (whiskerRightIso g y ≪≫ α_ p q y).symm (whiskerRightIso g' y' ≪≫ α_ p' q' y').symm := by
  rw [pasteNat_conjSquare_left, conjSquare_trans, conjSquare_trans]
  ext
  simp [conjSquare]

/-- A pasting from a split first square, with one end split. -/
theorem pasteNat_eq_conjSquare_split_left {a a' b b' c c' o : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {w₀ : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {p : a ⟶ o}
    {q : o ⟶ b} (n : u ≫ x₁' ≅ x₁ ≫ v) (m : v ≫ y' ≅ y ≫ w₀) (g : x₁ ≅ p ≫ q) :
    pasteNat n m =
      conjSquare (conjSquare (pasteNat (conjSquare n g (Iso.refl x₁')) m) (α_ p q y) (Iso.refl _))
        (whiskerRightIso g y ≪≫ α_ p q y).symm (Iso.refl _) := by
  rw [pasteNat_conjSquare_left, conjSquare_trans, conjSquare_trans]
  ext
  simp [conjSquare]

/-- Commuting legs of conjugates commute with the squares. -/
theorem legsComm_of_conjSquare {a a' b b' : D} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {x y : a ⟶ b}
    {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {e : x ≅ y} {e' : x' ≅ y'}
    {p : u ≫ y' ≅ y ≫ v} {q : u₂ ≫ y' ≅ y ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (hp : p = conjSquare n e e') (hq : q = conjSquare m e e') (h : LegsComm p q s t) :
    LegsComm n m s t := by
  subst hp hq
  unfold LegsComm at *
  simp only [conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc] at h
  rw [← cancel_mono (e.hom ▷ v₂), ← cancel_epi (u ◁ e'.inv)]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, h, whisker_exchange]

/-- An image of a reassociated square, with split composites. -/
theorem conjSquare_mapSquare_reassoc {E : Type u₁} [Bicategory.{w₁, v₁} E] (G : E ⥤ᵖ D)
    {p₀ p₁ p₂ p₃ q₁ q₂ : E} {u : p₀ ⟶ p₁} {f : p₁ ⟶ p₂} {f' : p₂ ⟶ p₃} {g : p₀ ⟶ q₁}
    {g' : q₁ ⟶ q₂} {U : q₂ ⟶ p₃} (S : u ≫ f ≫ f' ≅ (g ≫ g') ≫ U) :
    conjSquare (G.mapSquare (α_ u f f' ≪≫ S ≪≫ α_ g g' U).symm) (G.mapComp u f)
        (G.mapComp g' U) =
      (α_ _ _ _).symm ≪≫
        (conjSquare (G.mapSquare S) (G.mapComp g g') (G.mapComp f f')).symm ≪≫
          (α_ _ _ _).symm := by
  ext
  simp only [conjSquare, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂_comp,
    SymBicatComp.core_map₂_associator_inv]
  simp

/-- Commuting legs may be read on equal squares. -/
theorem legsComm_of_eq_squares {a a' b b' : D} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {n n' : u ≫ x' ≅ x ≫ v} {m m' : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂}
    (h : LegsComm n m s t) (hn : n = n') (hm : m = m') : LegsComm n' m' s t :=
  hn ▸ hm ▸ h

/-- A pasting with the second squares' ends split. -/
theorem pasteNat_conjSquare_right {a a' b b' c c' o o' : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {w₀ : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {p : b ⟶ o}
    {q : o ⟶ c} {p' : b' ⟶ o'} {q' : o' ⟶ c'} (n : u ≫ x₁' ≅ x₁ ≫ v) (m : v ≫ x₂' ≅ x₂ ≫ w₀)
    (e : x₂ ≅ p ≫ q) (e' : x₂' ≅ p' ≫ q') :
    conjSquare (pasteNat n m) (whiskerLeftIso x₁ e ≪≫ (α_ x₁ p q).symm)
        (whiskerLeftIso x₁' e' ≪≫ (α_ x₁' p' q').symm) =
      whiskerLeftIso u (α_ x₁' p' q') ≪≫ pasteNat n (conjSquare m e e') ≪≫
        whiskerRightIso (α_ x₁ p q).symm w₀ := by
  ext
  simp only [conjSquare, pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ x₁' ◁ e'.inv) ⊗≫ n.hom ▷ x₂' ⊗≫ x₁ ◁ m.hom ⊗≫
          x₁ ◁ e.hom ▷ w₀ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((u ≫ x₁') ◁ e'.inv ≫ n.hom ▷ x₂') ⊗≫ x₁ ◁ m.hom ⊗≫
          x₁ ◁ e.hom ▷ w₀ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A pasting with an image whose source composite is split. -/
theorem pasteNat_mapSquare_split {E : Type u₁} [Bicategory.{w₁, v₁} E] (G : E ⥤ᵖ D)
    {a a' : D} {b b' b₀ c c' : E} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ G.obj b}
    {x' : a' ⟶ G.obj b'} {f : b ⟶ b₀} {g : b₀ ⟶ c} {h : c ⟶ c'} {k : b' ⟶ c'}
    (n : u ≫ x' ≅ x ≫ G.map v) (κ : (f ≫ g) ≫ h ≅ v ≫ k) :
    pasteNat n (whiskerRightIso (G.mapComp f g).symm _ ≪≫ (G.mapComp (f ≫ g) h).symm ≪≫
        G.map₂Iso κ ≪≫ G.mapComp v k).symm ≪≫
        whiskerRightIso (α_ x (G.map f) (G.map g)).symm (G.map h) =
      conjSquare (pasteNat n (G.mapSquare κ.symm))
        (whiskerLeftIso x (G.mapComp f g) ≪≫ (α_ x (G.map f) (G.map g)).symm) (Iso.refl _) := by
  ext
  simp only [pasteNat, conjSquare, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.refl_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
  simp

end Core

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)
  (β : Braiding MC.toTensorAssociator) (c x y : C) (m : M)

/-- Passing at the point under an acting object, with split ends. -/
abbrev actPassSquare :
    B.actHom (𝟙 x) (moduleActApp B β y c (F.obj m)) ≫
        B.actHom (𝟙 x) (B.actHom (𝟙 y) (F.χApp c m)) ≫
          B.actHom (𝟙 x) (F.χApp y (A.actObj c m)) ≅
      (B.actHom (𝟙 x) (B.actHom (𝟙 c) (F.χApp y m)) ≫
          B.actHom (𝟙 x) (F.χApp c (A.actObj y m))) ≫
        B.actHom (𝟙 x) (F.map (moduleActApp A β y c m)) :=
  Bicategory.conjSquare (B.actNat (idNat (𝟙 x)) (passSquare F β y c m))
    ((actLeft B x).mapComp _ _) ((actLeft B x).mapComp _ _)

/-- The lift cell under an acting object, with a split end. -/
abbrev actLiftCell :
    B.actHom (𝟙 c) (B.assoc.inv.app ((x, y), F.obj m)) ≫
        B.actHom (𝟙 c) (F.χApp (MC.tensorObj x y) m) ≅
      (B.actHom (𝟙 c) (B.actHom (𝟙 x) (F.χApp y m)) ≫
          B.actHom (𝟙 c) (F.χApp x (A.actObj y m))) ≫
        B.actHom (𝟙 c) (F.map (A.assoc.inv.app ((x, y), m))) :=
  Bicategory.conjSquare (B.actNat (idNat (𝟙 c)) (liftCell F x y m))
    ((actLeft B c).mapComp _ _) (Iso.refl _)

variable (H : Hexagonators β)

/-- The image of the comparison, with split composites. -/
abbrev mapPairComparison :
    (F.map (moduleActApp A β x c (A.actObj y m)) ≫
        F.map (A.actHom (𝟙 x) (moduleActApp A β y c m))) ≫
        F.map (A.assoc.inv.app ((x, y), A.actObj c m)) ≅
      F.map (A.actHom (𝟙 c) (A.assoc.inv.app ((x, y), m))) ≫
        F.map (moduleActApp A β (MC.tensorObj x y) c m) :=
  whiskerRightIso (F.toPseudofunctor.mapComp _ _).symm _ ≪≫
    (F.toPseudofunctor.mapComp _ _).symm ≪≫
    F.toPseudofunctor.map₂Iso (pairComparison A H c x y m) ≪≫ F.toPseudofunctor.mapComp _ _

/-- The cube over split ends. -/
theorem legsComm_pairCube :
    LegsComm
      (sqVPaste (sqVPaste
        (pasteNat (moduleActNat B β x (𝟙 c) (F.χApp y m)).symm
          (passSquare F β x c (A.actObj y m)))
        (Bicategory.conjSquare
          (pasteNat (actPassSquare F β c x y m) (F.χNat (𝟙 x) (moduleActApp A β y c m)))
          (α_ _ _ _) (α_ _ _ _)))
        (pasteNat (assocInvIdNat B x y (F.χApp c m)).symm (liftCell F x y (A.actObj c m))))
      (sqVPaste
        (Bicategory.conjSquare
          (pasteNat (actLiftCell F c x y m) (F.χNat (𝟙 c) (A.assoc.inv.app ((x, y), m))))
          (α_ _ _ _) (Iso.refl _))
        (passSquare F β (MC.tensorObj x y) c m))
      (pairComparison B H c x y (F.obj m)).hom (mapPairComparison F β c x y m H).hom := by
  have hy : actSquare F (𝟙 x) (passSquare F β y c m) =
      Bicategory.conjSquare
        (Bicategory.conjSquare
          (pasteNat (actPassSquare F β c x y m) (F.χNat (𝟙 x) (moduleActApp A β y c m)))
          (α_ _ _ _) (α_ _ _ _))
        (endSplit F x c (F.χApp y m)) (endSplit F x y (F.χApp c m)) :=
    pasteNat_eq_conjSquare_split _ _ _ _
  have hc : actSquare F (𝟙 c) (liftCell F x y m) =
      Bicategory.conjSquare
        (Bicategory.conjSquare
          (pasteNat (actLiftCell F c x y m) (F.χNat (𝟙 c) (A.assoc.inv.app ((x, y), m))))
          (α_ _ _ _) (Iso.refl _))
        (endSplit F c x (F.χApp y m)) (Iso.refl _) :=
    pasteNat_eq_conjSquare_split_left _ _ _
  have hn : F.toPseudofunctor.compOver
      (F.toPseudofunctor.compOver (passAt F β x c (F.χApp y m))
        (actSquare F (𝟙 x) (passSquare F β y c m))) (liftAt F x y (F.χApp c m)) = _ :=
    (congrArg₂ F.toPseudofunctor.compOver
      ((congrArg₂ F.toPseudofunctor.compOver (passAt_eq F (F.χApp y m) β x c) hy).trans
        (compOver_conjSquare _ _ _ _ _))
      (liftAt_eq F x y (F.χApp c m))).trans (compOver_conjSquare _ _ _ _ _)
  have hn' : F.toPseudofunctor.compOver (actSquare F (𝟙 c) (liftCell F x y m))
      (passSquare F β (MC.tensorObj x y) c m) = _ :=
    (congrArg₂ F.toPseudofunctor.compOver hc (conjSquare_refl _).symm).trans
      (compOver_conjSquare _ _ _ _ _)
  have h := legsComm_of_conjSquare hn hn' (overCell_pairComparison F m H c x y)
  have h₁ := LegsComm.comp ((Pseudofunctor.OverCell.compOver_legsComm _ _).sqVPaste
    (LegsComm.refl _)) ((Pseudofunctor.OverCell.compOver_legsComm _ _).comp
    (h.comp (LegsComm.inv (Iso.refl _) (F.toPseudofunctor.mapComp _ _).symm
      (Pseudofunctor.OverCell.compOver_legsComm _ _))))
  refine LegsComm.of_eq h₁ ?_ ?_
  · erw [id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
    exact Category.id_comp _
  · simp only [mapPairComparison, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom]
    erw [Bicategory.whiskerLeft_id, Category.comp_id]
    rfl

/-- Passing twice, from the first passing: the square with split ends. -/
abbrev firstPassing :
    B.actHom (𝟙 c) (B.actHom (𝟙 x) (F.χApp y m)) ≫
        (moduleActApp B β x c (F.obj (A.actObj y m)) ≫
            B.actHom (𝟙 x) (F.χApp c (A.actObj y m))) ≫
          B.actHom (𝟙 x) (F.map (moduleActApp A β y c m)) ≅
      ((moduleActApp B β x c (B.actObj y (F.obj m)) ≫
            B.actHom (𝟙 x) (moduleActApp B β y c (F.obj m))) ≫
          B.actHom (𝟙 x) (B.actHom (𝟙 y) (F.χApp c m))) ≫
        B.actHom (𝟙 x) (F.χApp y (A.actObj c m)) :=
  Bicategory.conjSquare
    (pasteNat (moduleActNat B β x (𝟙 c) (F.χApp y m))
      ((actLeft B x).mapSquare (passComparison F β y c m).symm))
    (whiskerLeftIso _ ((actLeft B x).mapComp _ _) ≪≫ (α_ _ _ _).symm)
    (whiskerLeftIso _ ((actLeft B x).mapComp _ _) ≪≫ (α_ _ _ _).symm)

/-- Passing twice, from the second passing. -/
abbrev secondPassing :
    B.actHom (𝟙 c) (F.χApp x (A.actObj y m)) ≫
        (F.χApp c (A.actObj x (A.actObj y m)) ≫
            F.map (moduleActApp A β x c (A.actObj y m))) ≫
          F.map (A.actHom (𝟙 x) (moduleActApp A β y c m)) ≅
      ((moduleActApp B β x c (F.obj (A.actObj y m)) ≫
            B.actHom (𝟙 x) (F.χApp c (A.actObj y m))) ≫
          B.actHom (𝟙 x) (F.map (moduleActApp A β y c m))) ≫
        F.χApp x (A.actObj y (A.actObj c m)) :=
  pasteNat (passComparison F β x c (A.actObj y m)).symm
    (F.χNat (𝟙 x) (moduleActApp A β y c m)).symm

/-- The image of the comparison of two successive actions, with a split end. -/
abbrev joinedPassing :
    B.actHom (𝟙 c) (F.map (A.assoc.inv.app ((x, y), m))) ≫
        F.χApp c (A.actObj (MC.tensorObj x y) m) ≫
          F.map (moduleActApp A β (MC.tensorObj x y) c m) ≅
      ((F.χApp c (A.actObj x (A.actObj y m)) ≫
            F.map (moduleActApp A β x c (A.actObj y m))) ≫
          F.map (A.actHom (𝟙 x) (moduleActApp A β y c m))) ≫
        F.map (A.assoc.inv.app ((x, y), A.actObj c m)) :=
  Bicategory.conjSquare
    (pasteNat (F.χNat (𝟙 c) (A.assoc.inv.app ((x, y), m)))
      (F.toPseudofunctor.mapSquare (pairComparison A H c x y m).symm))
    (whiskerLeftIso _ (F.toPseudofunctor.mapComp _ _) ≪≫ (α_ _ _ _).symm) (Iso.refl _)

/-- **The law of the lift cell**: joining and then passing, against passing twice and then
joining. -/
theorem legsComm_liftLaw :
    LegsComm
      (sqVPaste
        (pasteNat (pairComparison B H c x y (F.obj m)).symm
          (assocInvIdNat B x y (F.χApp c m)).symm)
        (passComparison F β (MC.tensorObj x y) c m).symm)
      (sqVPaste (firstPassing F β c x y m)
        (sqVPaste (secondPassing F β c x y m) (joinedPassing F β c x y m H)))
      ((actLiftCell F c x y m).hom ≫ (α_ _ _ _).hom)
      ((liftCell F x y (A.actObj c m)).hom ≫ (α_ _ _ _).hom) := by
  refine legsComm_of_eq_squares (core_liftLaw _ _ _ _ _ _ _ _ _ _ _
    (core_cubeLaw (legsComm_pairCube F β c x y m H))) ?_ ?_
  · refine congrArg (sqVPaste _) ?_
    ext
    simp only [passComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom]
    simp
    rfl
  · refine congrArg₂ sqVPaste ?_ (congrArg₂ sqVPaste ?_ ?_)
    · have hm : Bicategory.conjSquare
          ((actLeft B x).mapSquare (passComparison F β y c m).symm)
          ((actLeft B x).mapComp _ _) ((actLeft B x).mapComp _ _) =
          (α_ _ _ _).symm ≪≫ (actPassSquare F β c x y m).symm ≪≫ (α_ _ _ _).symm := by
        rw [actPassSquare, ← mapSquare_actLeft]
        exact conjSquare_mapSquare_reassoc (actLeft B x) (passSquare F β y c m)
      exact ((pasteNat_conjSquare_right (moduleActNat B β x (𝟙 c) (F.χApp y m))
        ((actLeft B x).mapSquare (passComparison F β y c m).symm) _ _).trans
          (congrArg (fun k => whiskerLeftIso _ (α_ _ _ _) ≪≫
            pasteNat (moduleActNat B β x (𝟙 c) (F.χApp y m)) k ≪≫
              whiskerRightIso (α_ _ _ _).symm _) hm)).symm
    · ext
      simp only [secondPassing, passComparison, pasteNat, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      simp
    · exact pasteNat_mapSquare_split F.toPseudofunctor
        (F.χNat (𝟙 c) (A.assoc.inv.app ((x, y), m))) (pairComparison A H c x y m)

end FarTopology.Fusion

end
