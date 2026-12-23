/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Counts
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldFlatA
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldFlatB
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldFlatC
import Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldFlatD
import Canon.Lemmas.Subfactor.Connection.AutProduct

/-!
# The flat field of the Asaeda–Haagerup connection

Hypothesis 5) of the key lemma of Asaeda and Haagerup for index `(5 + √17) / 2` asks for a
non-zero map of bimodules from `S M S M` to `M S`. In the category of connections of the first
graph it is a flat field from the product `(σ α ᾱ)(σ α ᾱ)` to the product `α ᾱ σ`. The table of
the field is in `Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldTable`, and its `2218` intertwining
equations between elements of `ℤ[√17]` are checked in the files `FieldFlatA`, …, `FieldFlatD`;
here they are put together (`Subfactor.Shape.flat_of_plain`).

## Main statements

* `Subfactor.AsaedaHaagerup.exists_hom_ne_zero`: a non-zero morphism from
  `(S ⊗ G) ⊗ (S ⊗ G)` to `G ⊗ S`.
* `Subfactor.AsaedaHaagerup.bounds`: the hypotheses `CategoryTheory.AsaedaHaagerupCount.Bounds`
  of the counting argument hold for the algebra object and the flip.
-/

open CategoryTheory MonoidalCategory

namespace Subfactor

/-- A non-zero flat field gives a non-zero morphism of the category of connections. -/
theorem Connection.exists_hom_ne_zero_of_mem_flat {K : StringGraph} (hK : K.IsConnected)
    (γ γ' : ConnCat K)
    {c : Matrix (Connection.E (K := K) (L := K) γ') (Connection.E (K := K) (L := K) γ) ℂ}
    (hc : c ∈ Connection.Flat γ γ') (h0 : c ≠ 0) : ∃ f : γ ⟶ γ', f ≠ 0 := by
  refine ⟨InducedCategory.homMk (Connection.flatEquivHom hK γ γ' ⟨c, hc⟩), fun h => h0 ?_⟩
  have h1 : Connection.flatEquivHom hK γ γ' ⟨c, hc⟩ = 0 :=
    congrArg InducedCategory.Hom.hom h
  have h2 := (Connection.flatEquivHom hK γ γ').injective (h1.trans (map_zero _).symm)
  exact congrArg Subtype.val h2

namespace AsaedaHaagerup

/-- The intertwining equations hold at every pair of adjacent vertices. -/
theorem flatAt (a a' : graph.V) (h : graph.adj a a') : FlatAtPair a a' := by
  have h' := mem_adjPairs a a' h
  simp only [adjPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h'
  rcases h' with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [flatAtPair_0_1, flatAtPair_1_0, flatAtPair_1_2, flatAtPair_2_1, flatAtPair_2_3,
      flatAtPair_3_2, flatAtPair_3_4, flatAtPair_4_3, flatAtPair_4_5, flatAtPair_5_4,
      flatAtPair_5_6, flatAtPair_5_11, flatAtPair_6_5, flatAtPair_6_7, flatAtPair_7_6,
      flatAtPair_7_8, flatAtPair_8_7, flatAtPair_8_9, flatAtPair_9_8, flatAtPair_9_10,
      flatAtPair_10_9, flatAtPair_11_5, flatAtPair_11_12, flatAtPair_12_11, flatAtPair_12_13,
      flatAtPair_12_14, flatAtPair_13_12, flatAtPair_14_12]

/-- The field is flat. -/
theorem field_mem_flat :
    (Matrix.of fun (f : targetShape.conn.E) (e : sourceShape.conn.E) =>
      ((toReal (field (targetShape.plain f) (sourceShape.plain e)) *
        Real.sqrt (toReal (targetShape.plainD (targetShape.plain f))) /
          Real.sqrt (toReal (sourceShape.plainD (sourceShape.plain e))) : ℝ) : ℂ)) ∈
      Connection.Flat sourceShape.conn targetShape.conn :=
  Shape.flat_of_plain sourceShape targetShape field
    (fun _ _ h => if_neg h) flatAt

/-- The field is not zero. -/
theorem field_ne_zero :
    (Matrix.of fun (f : targetShape.conn.E) (e : sourceShape.conn.E) =>
      ((toReal (field (targetShape.plain f) (sourceShape.plain e)) *
        Real.sqrt (toReal (targetShape.plainD (targetShape.plain f))) /
          Real.sqrt (toReal (sourceShape.plainD (sourceShape.plain e))) : ℝ) : ℂ)) ≠ 0 :=
  Shape.flat_of_plain_ne_zero sourceShape targetShape field
    (((0, 1), 2) : (Fin 25 × Fin 25) × Fin 15)
    (((0, (13, 9)), (14, (7, 12))) : (Fin 15 × (Fin 25 × Fin 25)) × (Fin 15 × (Fin 25 × Fin 25)))
    ⟨⟨trivial, trivial, by decide⟩, trivial, by decide⟩
    ⟨⟨trivial, ⟨trivial, trivial, by decide⟩, by decide⟩,
      ⟨trivial, ⟨trivial, trivial, by decide⟩, by decide⟩, by decide⟩
    (toReal_pos (by decide)).ne'

/-- A non-zero morphism from `(S ⊗ G) ⊗ (S ⊗ G)` to `G ⊗ S`: hypothesis 5) of the key lemma. -/
theorem exists_hom_ne_zero :
    ∃ f : (flipObj ⊗ algebraObj) ⊗ (flipObj ⊗ algebraObj) ⟶ algebraObj ⊗ flipObj, f ≠ 0 :=
  Connection.exists_hom_ne_zero_of_mem_flat isConnected_graph _ _ field_mem_flat field_ne_zero

/-- The flip is an involution of the category of connections. -/
theorem nonempty_flipObj_tensor_flipObj_iso : Nonempty (flipObj ⊗ flipObj ≅ 𝟙_ (ConnCat graph)) :=
  Connection.nonempty_ofAut_tensor_self_iso flipEquiv adj_flipEquiv
    start_flipEquiv μ_flipEquiv (by decide)

/-- The hypotheses of the counting argument for index `(5 + √17) / 2` hold for the algebra object
and the flip of the Asaeda–Haagerup connection. -/
theorem bounds : CategoryTheory.AsaedaHaagerupCount.Bounds ℂ algebraObj flipObj where
  hom_unit_G := hom_unit_G
  hom_G_G := hom_G_G
  hom_GG_GG := hom_GG_GG
  hom_GGG_GG := hom_GGG_GG
  hom_GGG_GGG := hom_GGG_GGG
  hom_G_SG := hom_G_SG
  hom_G_GS := hom_G_GS
  hom_G_SGS := hom_G_SGS
  hom_SG_GS := hom_SG_GS
  hom_GG_SG := hom_GG_SG
  hom_GG_GS := hom_GG_GS
  hom_GG_SGS := hom_GG_SGS
  hom_GG_SGG := hom_GG_SGG
  hom_GSG_GS := hom_GSG_GS
  hom_SGS_GSG := hom_SGS_GSG
  hom_GSG_GG := hom_GSG_GG
  hom_GSG_SGG := hom_GSG_SGG
  ne_zero := exists_hom_ne_zero

end AsaedaHaagerup

end Subfactor
