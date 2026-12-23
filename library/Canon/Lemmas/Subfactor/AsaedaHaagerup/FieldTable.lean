/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.AsaedaHaagerup.Data
import Canon.Lemmas.Subfactor.Connection.Shape

/-!
# The table of the flat field of the Asaeda–Haagerup connection

Hypothesis 5) of the key lemma of Asaeda and Haagerup for index `(5 + √17) / 2` asks for a
non-zero map of bimodules from `S M S M` to `M S`. In the category of connections of the first
graph it is a flat field from the product `(σ α ᾱ)(σ α ᾱ)` to the product `α ᾱ σ`, where `α` is
the connection of Asaeda and Haagerup and `σ` the connection of the flip. In the scaled gauge of
`Subfactor.AsaedaHaagerup.data` such a field is a table of `198` elements of `ℤ[√17]`, indexed
by the pairs of parallel vertical paths, which intertwines the matrices of the two products.

This file holds the three connections as shapes (`Subfactor.Shape`), the table
`Subfactor.AsaedaHaagerup.field`, and the statement `Subfactor.AsaedaHaagerup.FlatAtPair a a'` of
the intertwining equations at one pair of adjacent vertices, with its decision procedure. The
`2218` equations are checked by evaluation, pair by pair, in the files
`Canon.Lemmas.Subfactor.AsaedaHaagerup.FieldFlatA`, …, `FieldFlatD`.
-/

namespace Subfactor

namespace AsaedaHaagerup

/-! ### The three connections as shapes -/

/-- The weights of the vertices of the first graph in the scaled gauge. -/
noncomputable abbrev gaugeWeight : graph.V → ℝ :=
  fun a => toReal (data.νK a)

/-- The weights of the vertices of the second graph in the scaled gauge. -/
noncomputable abbrev dualGaugeWeight : dualGraph.V → ℝ :=
  fun b => toReal (data.νL b)

/-- The gauge weights of the graph are positive. -/
theorem gaugeWeight_pos (a : graph.V) : 0 < gaugeWeight a :=
  data.νK_pos a

/-- The gauge weights of the dual graph are positive. -/
theorem dualGaugeWeight_pos (b : dualGraph.V) : 0 < dualGaugeWeight b :=
  data.νL_pos b

/-- The vertical edges out of a vertex of the first graph. -/
def outTable (n : ℕ) : List (Fin 25) :=
  ([[0], [14, 15], [1, 2], [16, 17], [3, 4], [18, 19, 20], [10, 11], [21], [12], [24], [13], [5, 6], [22, 23], [7], [8, 9]] : List (List (Fin 25))).getD n []

/-- The vertical edges into a vertex of the second graph. -/
def dualOutTable (n : ℕ) : List (Fin 25) :=
  ([[14], [0, 1], [15, 16], [2, 3], [17, 18], [4, 5, 10], [20, 21, 22], [6, 7, 12], [23, 24], [9, 13], [19], [8, 11]] : List (List (Fin 25))).getD n []

/-- The connection of Asaeda and Haagerup with its scaled presentation and its lists of edges. -/
noncomputable def connShape : Shape toReal graph dualGraph gaugeWeight dualGaugeWeight :=
  .leaf conn data.scaling (fun a => outTable a.1)
    (show ∀ (a : Fin 15) (e : Fin 25), e ∈ outTable a.1 ↔ sourceTable e.1 = a by decide)
    (show ∀ a : Fin 15, (outTable a.1).Nodup by decide)

/-- The conjugate connection. -/
noncomputable def dualShape : Shape toReal dualGraph graph dualGaugeWeight gaugeWeight :=
  .leaf conn.dual data.dualScaling (fun b => dualOutTable b.1)
    (show ∀ (b : Fin 12) (e : Fin 25), e ∈ dualOutTable b.1 ↔ targetTable e.1 = b by decide)
    (show ∀ b : Fin 12, (dualOutTable b.1).Nodup by decide)

/-- The connection of the flip. -/
noncomputable def flipShape : Shape toReal graph graph gaugeWeight gaugeWeight :=
  .leaf flip
    (Connection.Scaling.ofAut flipEquiv adj_flipEquiv start_flipEquiv μ_flipEquiv
      (fun a => congrArg toReal (weightTable_flipEquiv a)) gaugeWeight_pos)
    (fun a => [a]) (fun _ _ => List.mem_singleton) (fun a => List.nodup_singleton a)

/-- The product `α ᾱ`. -/
noncomputable def algebraShape : Shape toReal graph graph gaugeWeight gaugeWeight :=
  .node dualGaugeWeight_pos connShape dualShape

/-- The product `(σ α ᾱ)(σ α ᾱ)`. -/
noncomputable def sourceShape : Shape toReal graph graph gaugeWeight gaugeWeight :=
  .node gaugeWeight_pos (.node gaugeWeight_pos flipShape algebraShape)
    (.node gaugeWeight_pos flipShape algebraShape)

/-- The product `α ᾱ σ`. -/
noncomputable def targetShape : Shape toReal graph graph gaugeWeight gaugeWeight :=
  .node gaugeWeight_pos algebraShape flipShape

/-! ### The field -/

/-- The entries of the field, times `256`: the pair of the path `(f₁, f₂, ·)` of `α ᾱ σ` and the
path `(·, e₁, e₂, ·, e₃, e₄)` of `(σ α ᾱ)(σ α ᾱ)` at the key
`((((f₁ 25 + f₂) 25 + e₁) 25 + e₂) 25 + e₃) 25 + e₄`. -/
def fieldTable (n : ℕ) : ℤ√17 :=
  if n < 130469682 then (if n < 61018880 then (if n < 43127754 then (if n < 30647610 then (if n <
    30237662 then (if n < 20503912 then (if n < 9957738 then (if n = 599562 then ⟨256, 0⟩ else 0)
    else if n = 9957738 then ⟨256, 0⟩ else (if n = 10347662 then ⟨-128, -128⟩ else 0)) else if n
    = 20503912 then ⟨92, 4⟩ else (if n < 20895211 then (if n = 20894510 then ⟨-202, 58⟩ else 0)
    else if n = 20895211 then ⟨-104, 40⟩ else (0))) else if n = 30237662 then ⟨-202, 58⟩ else (if
    n < 30627786 then (if n < 30627760 then (if n = 30255187 then ⟨-104, 40⟩ else 0) else if n =
    30627760 then ⟨-698, 170⟩ else (0)) else if n = 30627786 then ⟨698, -170⟩ else (if n <
    30631360 then (if n = 30628260 then ⟨-897, 217⟩ else 0) else if n = 30631360 then ⟨-698, 170⟩
    else (0)))) else if n = 30647610 then ⟨698, -170⟩ else (if n < 41174630 then (if n < 40784510
    then (if n < 40784036 then (if n = 40784010 then ⟨-2576, 624⟩ else 0) else if n = 40784036
    then ⟨2576, -624⟩ else (0)) else if n = 40784510 then ⟨-3296, 800⟩ else (if n < 40803860 then
    (if n = 40787610 then ⟨-2576, 624⟩ else 0) else if n = 40803860 then ⟨2576, -624⟩ else (0)))
    else if n = 41174630 then ⟨-208, 48⟩ else (if n < 41178230 then (if n < 41175156 then (if n =
    41175130 then ⟨-928, 224⟩ else 0) else if n = 41175156 then ⟨-512, 128⟩ else (0)) else if n =
    41178230 then ⟨464, -112⟩ else (if n < 41194480 then (if n = 41192681 then ⟨-320, 64⟩ else 0)
    else if n = 41194480 then ⟨-464, 112⟩ else (0))))) else if n = 43127754 then ⟨464, -112⟩ else
    (if n < 50862630 then (if n < 50471536 then (if n < 43147578 then (if n < 43131328 then (if n
    = 43128254 then ⟨1440, -352⟩ else 0) else if n = 43131328 then ⟨8732, -2116⟩ else (if n =
    43131354 then ⟨-2576, 624⟩ else 0)) else if n = 43147578 then ⟨-8732, 2116⟩ else (if n <
    50471510 then (if n = 43147604 then ⟨2576, -624⟩ else 0) else if n = 50471510 then ⟨464,
    -112⟩ else (0))) else if n = 50471536 then ⟨-464, 112⟩ else (if n < 50488260 then (if n <
    50475110 then (if n = 50472010 then ⟨-928, 224⟩ else 0) else if n = 50475110 then ⟨-208, 48⟩
    else (0)) else if n = 50488260 then ⟨-512, 128⟩ else (if n < 50862130 then (if n = 50488961
    then ⟨-320, 64⟩ else 0) else if n = 50862130 then ⟨128, -32⟩ else (0)))) else if n = 50862630
    then ⟨168, -40⟩ else (if n < 52815754 then (if n < 50878880 then (if n < 50865730 then (if n
    = 50862656 then ⟨88, -24⟩ else 0) else if n = 50865730 then ⟨128, -32⟩ else (0)) else if n =
    50878880 then ⟨88, -24⟩ else (if n < 52815254 then (if n = 50878906 then ⟨72, -8⟩ else 0)
    else if n = 52815254 then ⟨-208, 48⟩ else (0))) else if n = 52815754 then ⟨-928, 224⟩ else
    (if n < 52832004 then (if n < 52818854 then (if n = 52818828 then ⟨-1572, 380⟩ else 0) else
    if n = 52818854 then ⟨464, -112⟩ else (0)) else if n = 52832004 then ⟨-512, 128⟩ else (if n <
    61018380 then (if n = 52835678 then ⟨-1744, 432⟩ else 0) else if n = 61018380 then ⟨-592,
    144⟩ else (0)))))) else if n = 61018880 then ⟨-760, 184⟩ else (if n < 99284510 then (if n <
    70849556 then (if n < 61426484 then (if n < 61035156 then (if n < 61021980 then (if n =
    61018906 then ⟨-424, 104⟩ else 0) else if n = 61021980 then ⟨-592, 144⟩ else (if n = 61035130
    then ⟨-424, 104⟩ else 0)) else if n = 61035156 then ⟨-248, 56⟩ else (if n < 61426458 then (if
    n = 61409033 then ⟨512, -128⟩ else 0) else if n = 61426458 then ⟨-192, 64⟩ else (0))) else if
    n = 61426484 then ⟨-464, 112⟩ else (if n < 63382552 then (if n < 63382526 then (if n =
    63365702 then ⟨-2008, 488⟩ else 0) else if n = 63382526 then ⟨-464, 112⟩ else (0)) else if n
    = 63382552 then ⟨1572, -380⟩ else (if n < 70835105 then (if n = 70833306 then ⟨-192, 64⟩ else
    0) else if n = 70835105 then ⟨512, -128⟩ else (0)))) else if n = 70849556 then ⟨-464, 112⟩
    else (if n < 91519532 then (if n < 81363282 then (if n < 73195626 then (if n = 73178827 then
    ⟨1922, -462⟩ else 0) else if n = 73195626 then ⟨-824, 200⟩ else (0)) else if n = 81363282
    then ⟨168, -40⟩ else (if n < 82538803 then (if n = 82535129 then ⟨848, -208⟩ else 0) else if
    n = 82538803 then ⟨3144, -760⟩ else (0))) else if n = 91519532 then ⟨-256, 0⟩ else (if n <
    99267786 then (if n < 99267760 then (if n = 93085650 then ⟨-256, 64⟩ else 0) else if n =
    99267760 then ⟨8732, -2116⟩ else (0)) else if n = 99267786 then ⟨-8732, 2116⟩ else (if n <
    99284036 then (if n = 99284010 then ⟨-2576, 624⟩ else 0) else if n = 99284036 then ⟨2576,
    -624⟩ else (0))))) else if n = 99284510 then ⟨1440, -352⟩ else (if n < 110595307 then (if n <
    99678230 then (if n < 99674630 then (if n < 99657806 then (if n = 99287610 then ⟨464, -112⟩
    else 0) else if n = 99657806 then ⟨-1744, 432⟩ else (if n = 99658380 then ⟨-1572, 380⟩ else
    0)) else if n = 99674630 then ⟨464, -112⟩ else (if n < 99675156 then (if n = 99675130 then
    ⟨-928, 224⟩ else 0) else if n = 99675156 then ⟨-512, 128⟩ else (0))) else if n = 99678230
    then ⟨-208, 48⟩ else (if n < 101628254 then (if n < 101627754 then (if n = 101611504 then
    ⟨8732, -2116⟩ else 0) else if n = 101627754 then ⟨-2576, 624⟩ else (0)) else if n = 101628254
    then ⟨-3296, 800⟩ else (if n < 101631354 then (if n = 101631328 then ⟨8732, -2116⟩ else 0)
    else if n = 101631354 then ⟨-2576, 624⟩ else (0)))) else if n = 110595307 then ⟨3144, -760⟩
    else (if n < 111787604 then (if n < 111784004 then (if n < 111767754 then (if n = 110612657
    then ⟨848, -208⟩ else 0) else if n = 111767754 then ⟨8032, -1952⟩ else (0)) else if n =
    111784004 then ⟨-2368, 576⟩ else (if n < 111787578 then (if n = 111784504 then ⟨-3040, 736⟩
    else 0) else if n = 111787578 then ⟨8032, -1952⟩ else (0))) else if n = 111787604 then
    ⟨-2368, 576⟩ else (if n < 119564630 then (if n < 119564056 then (if n = 119547806 then ⟨-464,
    112⟩ else 0) else if n = 119564056 then ⟨1572, -380⟩ else (0)) else if n = 119564630 then
    ⟨-2008, 488⟩ else (if n < 119955283 then (if n = 119937834 then ⟨-824, 200⟩ else 0) else if n
    = 119955283 then ⟨1922, -462⟩ else (0))))))) else if n = 130469682 then ⟨-256, 64⟩ else (if n
    < 203450520 then (if n < 183137994 then (if n < 182714896 then (if n < 172997396 then (if n <
    162451849 then (if n < 152733724 then (if n = 142577474 then ⟨-384, -128⟩ else 0) else if n =
    152733724 then ⟨256, 0⟩ else (if n = 153124321 then ⟨-32, 32⟩ else 0)) else if n = 162451849
    then ⟨-32, 32⟩ else (if n < 162842446 then (if n = 162841146 then ⟨-199, 47⟩ else 0) else if
    n = 162842446 then ⟨75, -19⟩ else (0))) else if n = 172997396 then ⟨897, -217⟩ else (if n <
    173387994 then (if n < 173387968 then (if n = 172998696 then ⟨-349, 85⟩ else 0) else if n =
    173387968 then ⟨-168, 40⟩ else (0)) else if n = 173387994 then ⟨-1944, 472⟩ else (if n <
    173389320 then (if n = 173388020 then ⟨2112, -512⟩ else 0) else if n = 173389320 then ⟨-672,
    160⟩ else (0)))) else if n = 182714896 then ⟨-168, 40⟩ else (if n < 183105494 then (if n <
    182748696 then (if n < 182747396 then (if n = 182731146 then ⟨-1944, 472⟩ else 0) else if n =
    182747396 then ⟨2112, -512⟩ else (0)) else if n = 182748696 then ⟨-672, 160⟩ else (if n <
    183105468 then (if n = 183104920 then ⟨611, -149⟩ else 0) else if n = 183105468 then ⟨-116,
    28⟩ else (0))) else if n = 183105494 then ⟨760, -184⟩ else (if n < 183121744 then (if n <
    183121718 then (if n = 183105520 then ⟨-644, 156⟩ else 0) else if n = 183121718 then ⟨760,
    -184⟩ else (0)) else if n = 183121744 then ⟨3464, -840⟩ else (if n < 183137968 then (if n =
    183121770 then ⟨-4224, 1024⟩ else 0) else if n = 183137968 then ⟨-644, 156⟩ else (0))))) else
    if n = 183137994 then ⟨-4224, 1024⟩ else (if n < 193294270 then (if n < 193261770 then (if n
    < 193261170 then (if n < 183138568 then (if n = 183138020 then ⟨4868, -1180⟩ else 0) else if
    n = 183138568 then ⟨611, -149⟩ else (if n = 183139320 then ⟨-1288, 312⟩ else 0)) else if n =
    193261170 then ⟨-611, 149⟩ else (if n < 193261744 then (if n = 193261718 then ⟨-64, 16⟩ else
    0) else if n = 193261744 then ⟨-296, 72⟩ else (0))) else if n = 193261770 then ⟨360, -88⟩
    else (if n < 193278020 then (if n < 193277994 then (if n = 193277968 then ⟨-296, 72⟩ else 0)
    else if n = 193277994 then ⟨1944, -472⟩ else (0)) else if n = 193278020 then ⟨-1648, 400⟩
    else (if n < 193294244 then (if n = 193294218 then ⟨360, -88⟩ else 0) else if n = 193294244
    then ⟨-1648, 400⟩ else (0)))) else if n = 193294270 then ⟨1288, -312⟩ else (if n < 203418020
    then (if n < 203417420 then (if n < 193295570 then (if n = 193294818 then ⟨-611, 149⟩ else 0)
    else if n = 193295570 then ⟨-152, 40⟩ else (0)) else if n = 203417420 then ⟨-1397, 339⟩ else
    (if n < 203417994 then (if n = 203417968 then ⟨-116, 28⟩ else 0) else if n = 203417994 then
    ⟨-760, 184⟩ else (0))) else if n = 203418020 then ⟨876, -212⟩ else (if n < 203434270 then (if
    n < 203434244 then (if n = 203434218 then ⟨-760, 184⟩ else 0) else if n = 203434244 then
    ⟨3464, -840⟩ else (0)) else if n = 203434270 then ⟨-2704, 656⟩ else (if n < 203450494 then
    (if n = 203450468 then ⟨876, -212⟩ else 0) else if n = 203450494 then ⟨-2704, 656⟩ else
    (0)))))) else if n = 203450520 then ⟨1828, -444⟩ else (if n < 223013020 then (if n <
    204233098 then (if n < 203841692 then (if n < 203824842 then (if n < 203451820 then (if n =
    203451068 then ⟨-1397, 339⟩ else 0) else if n = 203451820 then ⟨-104, 24⟩ else (if n =
    203808592 then ⟨-104, 24⟩ else 0)) else if n = 203824842 then ⟨-1184, 288⟩ else (if n <
    203841666 then (if n = 203841092 then ⟨1288, -312⟩ else 0) else if n = 203841666 then ⟨2008,
    -488⟩ else (0))) else if n = 203841692 then ⟨-2008, 488⟩ else (if n < 204215522 then (if n <
    204199272 then (if n = 204198672 then ⟨2008, -488⟩ else 0) else if n = 204199272 then ⟨-1056,
    256⟩ else (0)) else if n = 204215522 then ⟨1520, -368⟩ else (if n < 204233072 then (if n =
    204231772 then ⟨-464, 112⟩ else 0) else if n = 204233072 then ⟨-256, 64⟩ else (0)))) else if
    n = 204233098 then ⟨256, -64⟩ else (if n < 213931873 then (if n < 213167968 then (if n <
    213167420 then (if n = 213151170 then ⟨2008, -488⟩ else 0) else if n = 213167420 then ⟨-2008,
    488⟩ else (0)) else if n = 213167968 then ⟨-104, 24⟩ else (if n < 213168020 then (if n =
    213167994 then ⟨-1184, 288⟩ else 0) else if n = 213168020 then ⟨1288, -312⟩ else (0))) else
    if n = 213931873 then ⟨-720, 176⟩ else (if n < 213949272 then (if n < 213948672 then (if n =
    213932422 then ⟨-3580, 868⟩ else 0) else if n = 213948672 then ⟨3580, -868⟩ else (0)) else if
    n = 213949272 then ⟨-1856, 448⟩ else (if n < 223012994 then (if n = 223012968 then ⟨-1056,
    256⟩ else 0) else if n = 223012994 then ⟨1520, -368⟩ else (0))))) else if n = 223013020 then
    ⟨-464, 112⟩ else (if n < 223811848 then (if n < 223404192 then (if n < 223030570 then (if n <
    223014320 then (if n = 223013568 then ⟨2008, -488⟩ else 0) else if n = 223014320 then ⟨-256,
    64⟩ else (0)) else if n = 223030570 then ⟨256, -64⟩ else (if n < 223404166 then (if n =
    223403592 then ⟨-1856, 448⟩ else 0) else if n = 223404166 then ⟨-3580, 868⟩ else (0))) else
    if n = 223404192 then ⟨3580, -868⟩ else (if n < 223795572 then (if n < 223794272 then (if n =
    223421641 then ⟨-720, 176⟩ else 0) else if n = 223794272 then ⟨-1184, 288⟩ else (0)) else if
    n = 223795572 then ⟨464, -112⟩ else (if n < 223811822 then (if n = 223795598 then ⟨-464, 112⟩
    else 0) else if n = 223811822 then ⟨-464, 112⟩ else (0)))) else if n = 223811848 then ⟨464,
    -112⟩ else (if n < 234341665 then (if n < 233951848 then (if n < 233951822 then (if n =
    233950522 then ⟨-1856, 448⟩ else 0) else if n = 233951822 then ⟨720, -176⟩ else (0)) else if
    n = 233951848 then ⟨-720, 176⟩ else (if n < 233968098 then (if n = 233968072 then ⟨-720, 176⟩
    else 0) else if n = 233968098 then ⟨720, -176⟩ else (0))) else if n = 234341665 then ⟨3580,
    -868⟩ else (if n < 243587498 then (if n < 234359140 then (if n = 234359114 then ⟨-1056, 256⟩
    else 0) else if n = 234359140 then ⟨1056, -256⟩ else (0)) else if n = 243587498 then ⟨-1056,
    256⟩ else (if n < 243604297 then (if n = 243603748 then ⟨1056, -256⟩ else 0) else if n =
    243604297 then ⟨3580, -868⟩ else (0)))))))

/-- The field on the pairs of plain paths: the entry of the table at the pairs of parallel paths,
zero at the others. -/
noncomputable def field (f : (Fin 25 × Fin 25) × Fin 15)
    (e : (Fin 15 × (Fin 25 × Fin 25)) × (Fin 15 × (Fin 25 × Fin 25))) : ℤ√17 :=
  if targetShape.startOf f = sourceShape.startOf e ∧ targetShape.endOf f = sourceShape.endOf e then
    fieldTable (((((f.1.1.1 * 25 + f.1.2.1) * 25 + e.1.2.1.1) * 25 + e.1.2.2.1) * 25 +
      e.2.2.1.1) * 25 + e.2.2.2.1)
  else 0

/-- The intertwining equations at the vertical paths of the target out of the vertex `a` and the
vertical paths of the source out of the vertex `a'`. -/
def FlatAtPair (a a' : graph.V) : Prop :=
  targetShape.AllFrom a fun f => sourceShape.AllFrom a' fun e' =>
    targetShape.plainκ * ((sourceShape.sumFrom a fun e => field f e * sourceShape.plainS e e') *
        sourceShape.plainD e') =
      sourceShape.plainκ *
        targetShape.sumFrom a' fun f' => targetShape.plainS f f' * targetShape.plainD f' *
          field f' e'

/-- Flatness at a pair of vertices is decidable. -/
noncomputable instance (a a' : graph.V) : Decidable (FlatAtPair a a') := by
  unfold FlatAtPair
  infer_instance

/-- The ordered pairs of adjacent vertices of the first graph. -/
def adjPairs : List (Fin 15 × Fin 15) :=
  [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4), (5, 6), (5,
    11), (6, 5), (6, 7), (7, 6), (7, 8), (8, 7), (8, 9), (9, 8), (9, 10), (10, 9), (11, 5), (11,
    12), (12, 11), (12, 13), (12, 14), (13, 12), (14, 12)]

/-- Every pair of adjacent vertices of the graph is in the list `adjPairs`. -/
theorem mem_adjPairs : ∀ a a' : Fin 15, graph.adj a a' → (a, a') ∈ adjPairs := by
  decide +kernel

end AsaedaHaagerup

end Subfactor
